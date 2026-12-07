import IOPKnowledge.Conditioning
import Mathlib.Logic.Equiv.Fin.Basic

open IOPContract

namespace StageProgram

structure Claim where
  State : Type
  valid : State → Bool

/-- A reduction receives its adversarial message before drawing its fresh challenge. -/
structure Reduction (A B : Claim) where
  Msg : Type
  Rand : Type
  finite : Fintype Rand
  advance : A.State → Msg → Rand → B.State
  error : ℚ
  nonneg : 0 ≤ error
  sound : ∀ s m, A.valid s = false →
    @prob Rand finite (fun r => B.valid (advance s m r)) ≤ error

/-- A fixed prefix selects a reduction, its input state and the next prover message.
Only its challenge is sampled by the wire experiment. -/
structure Application (R : Type) where
  {input output : Claim}
  row : Reduction input output
  state : input.State
  message : row.Msg
  coin : R ≃ row.Rand

def Application.accept {R} (a : Application R) (r : R) : Bool :=
  a.output.valid (a.row.advance a.state a.message (a.coin r))

/-- Instantiate the transition after decoding the prefix. Its state space, challenge codec,
message and error may all depend on the decoded value. -/
theorem Application.refine {R D : Type} [Fintype R] (decoder : Option D)
    (step : D → Application R) (event : R → Bool) {budget : ℚ} (nonneg : 0 ≤ budget)
    (bound : ∀ d, decoder = some d → (step d).row.error ≤ budget)
    (invalid : ∀ d, decoder = some d → (step d).input.valid (step d).state = false)
    (included : ∀ r, event r = true → ∃ d, decoder = some d ∧ (step d).accept r = true) :
    prob event ≤ budget := by
  classical
  cases h : decoder with
  | none =>
    apply IOPKnowledge.Conditioning.prob_le_of_false _ nonneg
    intro r
    apply Bool.eq_false_iff.mpr
    intro hr
    obtain ⟨d, hd, _⟩ := included r hr
    simp [h] at hd
  | some d =>
    let a := step d
    let inst := a.row.finite
    have incl : ∀ r, event r = true → a.accept r = true := by
      intro r hr
      obtain ⟨d', hd, ok⟩ := included r hr
      cases (Option.some.inj (h.symm.trans hd))
      exact ok
    let outcome := fun r => a.output.valid (a.row.advance a.state a.message r)
    have reindex := IOPKnowledge.Conditioning.prob_comp_equiv a.coin outcome
    have sound : prob outcome ≤ a.row.error := a.row.sound a.state a.message (invalid d h)
    exact (IOPKnowledge.Conditioning.prob_mono incl).trans (reindex.le.trans (sound.trans (bound d h)))

/-- A test against two committed objects fixes both decoded values before the
challenge. Any accepting wire trace supplies those same two values. -/
theorem Application.testPair {R C A B : Type} [Fintype R] [Fintype C]
    (coin : R ≃ C) (left : Option A) (right : Option B) (event : R → Bool)
    (test : A → B → C → Bool) {budget : ℚ} (nonneg : 0 ≤ budget)
    (sound : ∀ a b, left = some a → right = some b → prob (test a b) ≤ budget)
    (included : ∀ r, event r = true →
      ∃ a b, left = some a ∧ right = some b ∧ test a b (coin r) = true) :
    prob event ≤ budget := by
  cases hl : left with
  | none =>
    apply IOPKnowledge.Conditioning.prob_le_of_false _ nonneg
    exact fun r => Bool.eq_false_iff.mpr fun hr => by simpa [hl] using (included r hr)
  | some a =>
    cases hr : right with
    | none =>
      apply IOPKnowledge.Conditioning.prob_le_of_false _ nonneg
      exact fun r => Bool.eq_false_iff.mpr fun he => by simpa [hr] using (included r he)
    | some b =>
      have h : ∀ r, event r = true → test a b (coin r) = true := fun r he => by
        simpa [hl, hr] using (included r he)
      exact (IOPKnowledge.Conditioning.prob_mono h).trans
        ((IOPKnowledge.Conditioning.prob_comp_equiv coin (test a b)).le.trans (sound a b hl hr))

inductive Block : Claim → Claim → Type 1 where
  | skip (A : Claim) : Block A A
  | atom {A B} : Reduction A B → Block A B
  | seq {A B C} : Block A B → Block B C → Block A C

namespace Block
variable {A B C : Claim}

def repeatBlock (p : Block A A) : ℕ → Block A A
  | 0 => .skip A
  | n+1 => .seq (repeatBlock p n) p

/-- Consecutive indexed instances allow the claim and its state to change at
each iteration, as happens when a fold halves the current live oracle. -/
def foreach (claims : ℕ → Claim) : (n : ℕ) →
    ((j : Fin n) → Block (claims j.val) (claims (j.val+1))) → Block (claims 0) (claims n)
  | 0, _ => .skip _
  | n+1, row => .seq (foreach claims n (fun j => row j.castSucc)) (row (Fin.last n))

def length : {A B : Claim} → Block A B → ℕ
  | _, _, .skip _ => 0
  | _, _, .atom _ => 1
  | _, _, .seq p q => p.length + q.length

theorem length_foreach_atoms (claims : ℕ → Claim) (n : ℕ)
    (row : (j : Fin n) → Reduction (claims j.val) (claims (j.val+1))) :
    (foreach claims n (fun j => atom (row j))).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (foreach claims n (fun j => atom (row j.castSucc))).length + 1 = n+1
    rw [ih]

def Position : {A B : Claim} → Block A B → Type
  | _, _, .skip _ => Empty
  | _, _, .atom _ => Unit
  | _, _, .seq p q => Sum p.Position q.Position

def coordinates : {A B : Claim} → (p : Block A B) → p.Position ≃ Fin p.length
  | _, _, .skip _ => Equiv.equivOfIsEmpty Empty (Fin 0)
  | _, _, .atom _ => Equiv.ofUnique Unit (Fin 1)
  | _, _, .seq p q => (p.coordinates.sumCongr q.coordinates).trans finSumFinEquiv

def Transcript : {A B : Claim} → Block A B → Type
  | _, _, .skip _ => Unit
  | _, _, .atom a => a.Msg × a.Rand
  | _, _, .seq p q => p.Transcript × q.Transcript

def run : {A B : Claim} → (p : Block A B) → A.State → p.Transcript → B.State
  | _, _, .skip _, s, _ => s
  | _, _, .atom a, s, t => a.advance s t.1 t.2
  | _, _, .seq p q, s, t => q.run (p.run s t.1) t.2

/-- The only data available at a position are messages and coins from
strictly earlier rounds. At a right position we run the entire left block. -/
def Prior : {A B : Claim} → (p : Block A B) → p.Position → Type
  | _, _, .skip _, i => nomatch i
  | _, _, .atom _, _ => Unit
  | _, _, .seq p q, i => Sum.elim p.Prior (fun j => p.Transcript × q.Prior j) i

structure Site where
  input : Claim
  output : Claim
  row : Reduction input output

def atPos : {A B : Claim} → (p : Block A B) → p.Position → Site
  | _, _, .skip _, i => nomatch i
  | _, _, .atom a, _ => ⟨_, _, a⟩
  | _, _, .seq p q, i => Sum.elim p.atPos q.atPos i

def before : {A B : Claim} → (p : Block A B) → (i : p.Position) → A.State → p.Prior i → (p.atPos i).input.State
  | _, _, .skip _, i, _ => nomatch i
  | _, _, .atom _, _, s => fun _ => s
  | _, _, .seq p q, i, s => by
    rcases i with i | j
    · exact p.before i s
    · exact fun t => q.before j (p.run s t.1) t.2

/-- Local error at any position of the composed protocol, conditioned on a
false input claim, even for a randomized, correlated selection of the entire
prefix and next message. A fresh challenge is drawn from the row's own space. -/
theorem conditional (p : Block A B) (i : p.Position)
    {T : Type} [Fintype T] (x : T → A.State) (history : T → p.Prior i)
    (msg : T → (p.atPos i).row.Msg) :
    let site := p.atPos i
    letI := site.row.finite
    let s := fun t => p.before i (x t) (history t)
    condProb (Ω := T × site.row.Rand)
        (fun z => site.output.valid (site.row.advance (s z.1) (msg z.1) z.2))
        (fun z => !(site.input.valid (s z.1))) ≤ site.row.error := by
  let site := p.atPos i
  let inst : Fintype site.row.Rand := site.row.finite
  exact @IOPKnowledge.Conditioning.condProb_prod_le_of_fiber T site.row.Rand _ inst
    (fun t => !(site.input.valid (p.before i (x t) (history t))))
    (fun t r => site.output.valid (site.row.advance (p.before i (x t) (history t)) (msg t) r))
    site.row.error site.row.nonneg (fun t h => site.row.sound _ _ (by simpa using h))

/-- Each numeric round of the AST uses its own finite challenge type and
transition budget, for every adversarial strategy on earlier coins. -/
def Certified (p : Block A B) : Prop :=
  ∀ k : Fin p.length, let i := p.coordinates.symm k
    let site := p.atPos i
    letI := site.row.finite
    ∀ {T : Type} [Fintype T] (x : T → A.State) (h : T → p.Prior i) (m : T → site.row.Msg),
      condProb (Ω := T × site.row.Rand)
          (fun z => site.output.valid (site.row.advance (p.before i (x z.1) (h z.1)) (m z.1) z.2))
          (fun z => !(site.input.valid (p.before i (x z.1) (h z.1)))) ≤ site.row.error

theorem certified (p : Block A B) : p.Certified :=
  fun _ _ _ x h m => p.conditional _ x h m

end Block
end StageProgram

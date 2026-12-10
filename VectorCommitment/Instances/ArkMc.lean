import VectorCommitment.Instances.ArkMc.Spec.Tree
import VectorCommitment.Instances.ArkMc.Deterministic.Completeness
import VectorCommitment.Instances.ArkMc.Deterministic.Binding
import VectorCommitment.Instances.ArkMc.Spec.Contract
import VectorCommitment.Instances.ArkMc.Spec.Encoding
import VectorCommitment.Instances.ArkMc.Spec.Placement
import VectorCommitment.Instances.ArkMc.Spec.Based
import VectorCommitment.Instances.ArkMc.Spec.BasedContract
import VectorCommitment.Instances.ArkMc.Rom.Security
import VectorCommitment.Instances.ArkMc.Rom.RomVerify
import VectorCommitment.Instances.ArkMc.Rom.BindingRom
import VectorCommitment.Instances.ArkMc.Rom.ExtractDescent
import VectorCommitment.Instances.ArkMc.Rom.Extract
import VectorCommitment.Instances.ArkMc.Hiding.PrivacyTrees
import VectorCommitment.Instances.ArkMc.Hiding.PrivacyForest
import VectorCommitment.Instances.ArkMc.Hiding.PrivacyInstance
import VectorCommitment.Instances.ArkMc.Rom.ExtractOpening
import VectorCommitment.Instances.ArkMc.Hiding.Privacy
import VectorCommitment.Instances.ArkMc.Hiding.EquivocationTree
import VectorCommitment.Instances.ArkMc.Counterexamples.EquivocationCounter
import VectorCommitment.Instances.ArkMc.Hiding.Equivocation
import VectorCommitment.Instances.ArkMc.Counterexamples.CoinsCounter
import VectorCommitment.Instances.ArkMc.Counterexamples.FitCounter
import VectorCommitment.Instances.ArkMc.Rom.BasedRom
import VectorCommitment.Instances.ArkMc.Rom.ExtractBased
import VectorCommitment.Instances.ArkMc.Implements

/-! # ark-mc's Merkle construction in the vector-commitment contract

See `VectorCommitment/ARK_MC.md` for the review and the status of every
property of the book.
-/

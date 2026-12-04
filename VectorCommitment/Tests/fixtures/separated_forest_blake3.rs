fn main() {
    for (sid, start, depth) in [(b'A', 0u8, 2u16), (b'B', 4, 1)] {
        let hash = |level: u16, index: usize, count: u8, body: &[u8]| {
            let mut h = blake3::Hasher::new();
            h.update(&[b'P'; 32])
                .update(&[sid; 32])
                .update(&level.to_be_bytes())
                .update(&(index as u64 + 1).to_be_bytes())
                .update(&[count])
                .update(body);
            let digest = h.finalize();
            println!("{}", digest.to_hex());
            *digest.as_bytes()
        };
        let mut xs: Vec<_> = (0..(1usize << depth))
            .map(|i| {
                let pos = start + i as u8;
                let mut body = vec![pos; 16];
                body.extend([16 + pos; 16]);
                hash(depth, i, 1, &body)
            })
            .collect();
        for level in (0..depth).rev() {
            xs = xs
                .chunks_exact(2)
                .enumerate()
                .map(|(i, pair)| hash(level, i, 2, &pair.concat()))
                .collect();
        }
    }
}

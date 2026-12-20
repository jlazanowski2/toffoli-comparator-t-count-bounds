import Paper2Bounds.ArbitraryWorkspaceBounds

/- Exact finite-table circuit bounds for the reversible k-bit comparator CMP_k at
   k = 8, 16, 32, 64 with arbitrary normalized pure final workspace (pure stabilizer
   initial workspace, no measurements). Each numeric exclusion is kernel-reduced via
   Counting.exclude using Counting.Covers (which does not use even-parity-only filtering). -/
namespace Paper2Bounds

theorem cmp_gen_8_certified {a : Nat} {circ : Circuit (2 * 8 + 1 + a)}
    (h : ImplementsCMPGen 8 a circ) : 19 ≤ tCount circ :=
  Counting.exclude (comparator_gen_covers (by decide) h) 2 (by decide +kernel)

theorem cmp_gen_16_certified {a : Nat} {circ : Circuit (2 * 16 + 1 + a)}
    (h : ImplementsCMPGen 16 a circ) : 37 ≤ tCount circ :=
  Counting.exclude (comparator_gen_covers (by decide) h) 4 (by decide +kernel)

theorem cmp_gen_32_certified {a : Nat} {circ : Circuit (2 * 32 + 1 + a)}
    (h : ImplementsCMPGen 32 a circ) : 73 ≤ tCount circ :=
  Counting.exclude (comparator_gen_covers (by decide) h) 8 (by decide +kernel)

theorem cmp_gen_64_certified {a : Nat} {circ : Circuit (2 * 64 + 1 + a)}
    (h : ImplementsCMPGen 64 a circ) : 144 ≤ tCount circ :=
  Counting.exclude (comparator_gen_covers (by decide) h) 15 (by decide +kernel)

end Paper2Bounds

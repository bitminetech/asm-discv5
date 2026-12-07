import Proofs.Discv5ZeroRISCV64
import Requirements.Discv5ZeroRISCV64

namespace Discv5.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.StoreBE.RISCV64 (Placement pointer patchRAM outputMemory)

theorem trace_length (base p : Address) (n : Nat) : (publicTrace base p n).length = 5 * n + 2 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [publicTrace, round, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem trace_site {base p : Address} {n : Nat} {e : Access} (seen : e ∈ publicTrace base p n) :
    ∃ i : Fin 6, ∃ address, e = observe base address (siteAt i) := by
  induction n generalizing p with
  | zero =>
    simp only [publicTrace, done, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact ⟨0, 0, rfl⟩
    · exact ⟨5, 0, rfl⟩
  | succ n ih =>
    rw [publicTrace, List.mem_append] at seen
    rcases seen with phase | rest
    · simp only [round, List.mem_cons, List.not_mem_nil, or_false] at phase
      rcases phase with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, p, rfl⟩
      · exact ⟨1, p, rfl⟩
      · exact ⟨2, p, rfl⟩
      · exact ⟨3, p, rfl⟩
      · exact ⟨4, p, rfl⟩
    · exact ih rest

theorem trace_write {base p a : Address} {n : Nat} {e : Access} (seen : e ∈ publicTrace base p n)
    (writes : e.write = some a) : ∃ i < n, a = p + BitVec.ofNat 64 i := by
  induction n generalizing p with
  | zero =>
    simp only [publicTrace, done, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl <;> contradiction
  | succ n ih =>
    rw [publicTrace, List.mem_append] at seen
    rcases seen with phase | rest
    · simp only [round, List.mem_cons, List.not_mem_nil, or_false] at phase
      rcases phase with rfl | rfl | rfl | rfl | rfl <;> try contradiction
      exact ⟨0, by omega, by simpa using (Option.some.inj writes).symm⟩
    · obtain ⟨i, hi, eq⟩ := ih rest
      refine ⟨1 + i, by omega, ?_⟩
      rw [eq]
      exact address_offset p 1 i

theorem trace_granted {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {s : Discv5.LoadBE.RISCV64.Machine} (entry : Entry layout ordinary base s) {e : Access}
    (seen : e ∈ publicTrace base (pointer s) (count s).toNat) : Granted layout base s e := by
  obtain ⟨i, a, eq⟩ := trace_site seen
  have checked := geometry (siteMember i)
  refine ⟨?_, ?_, ?_⟩
  · rw [eq]
    apply offset_in_region entry.codeValid
    have fits := checked.2.1
    change (siteAt i).offset + 2 ≤ 16 at fits
    change (siteAt i).offset < 16
    omega
  · intro g granule j hj
    rw [eq] at granule
    have covers := covered_granules entry.codeValid entry.aligned checked granule j hj
    exact ⟨covers, entry.env.execGrant _ covers⟩
  · intro address write
    obtain ⟨index, within, rfl⟩ := trace_write seen write
    have owned := offset_in_region entry.outputValid within
    exact ⟨owned, entry.env.writeGrant _ owned⟩

theorem fill_cell (layout : Placement) (s : Discv5.LoadBE.RISCV64.Machine) (p : Address)
    (n address : Nat) : (fill layout s p n).mem[address]? =
      if ∃ index < n, address = (layout.physical (p + BitVec.ofNat 64 index)).toNat
      then some 0 else s.mem[address]? := by
  classical
  induction n generalizing p s with
  | zero =>
    change s.mem[address]? = _
    simp
  | succ n ih =>
    have split : (∃ i < n + 1, address = (layout.physical (p + BitVec.ofNat 64 i)).toNat) ↔
        address = (layout.physical p).toNat ∨
          ∃ i < n, address = (layout.physical (p + 1 + BitVec.ofNat 64 i)).toNat := by
      constructor
      · rintro ⟨i, h, eq⟩
        cases i with
        | zero => exact .inl (by simpa using eq)
        | succ i =>
          exact .inr ⟨i, by omega, by
            change address = (layout.physical (p + BitVec.ofNat 64 1 + BitVec.ofNat 64 i)).toNat
            rwa [address_offset, Nat.add_comm 1 i]⟩
      · rintro (first | ⟨i, hi, later⟩)
        · exact ⟨0, by omega, by simpa using first⟩
        · exact ⟨1 + i, by omega, by
            change address = (layout.physical (p + BitVec.ofNat 64 1 + BitVec.ofNat 64 i)).toNat at later
            rwa [address_offset] at later⟩
    change (fill layout (patchRAM s (layout.physical p) 0) (p + 1) n).mem[address]? = _
    rw [ih]
    simp only [split]
    by_cases tail : ∃ i < n, address = (layout.physical (p + 1 + BitVec.ofNat 64 i)).toNat
    · rw [if_pos tail, if_pos (Or.inr tail)]
    · rw [if_neg tail]
      by_cases current : address = (layout.physical p).toNat
      · rw [if_pos (Or.inl current)]
        simp [current, patchRAM]
      · rw [if_neg (fun covered => covered.elim current tail)]
        simp [patchRAM, Std.ExtHashMap.getElem?_insert, Ne.symm current]

end Discv5.Zero.RISCV64

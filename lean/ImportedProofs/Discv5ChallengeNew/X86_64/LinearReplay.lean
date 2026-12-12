import ImportedProofs.Discv5ChallengeNew.X86_64.WrapperStep
import ImportedProofs.Discv5ChallengeNew.X86_64.Setup

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)

def wrapperFrames (s : Cpu) (sha : Val) (v t : Cpu) (events : List Event) : Prop :=
  WrapperReplay s.rip (continuation s) v events t ∧ Random.X86_64.Audited (scope s sha) events

theorem wrapperFrames.append {s v m t : Cpu} {sha : Val} {left right : List Event}
    (a : wrapperFrames s sha v m left) (b : wrapperFrames s sha m t right) :
    wrapperFrames s sha v t (left ++ right) :=
  ⟨a.1.append b.1, Random.X86_64.audited_append a.2 b.2⟩

theorem wrapper_linear {s v : Cpu} {sha d a} {off : Nat} {op : Instr} {data : List DataAccess}
    (entry : Entry s sha d a) (phase : WrapperPlacement (s := s) sha v off)
    (listed : off ∈ offsets) (fit : off + op.len ≤ extent) (site : off < extent)
    (decoded : fetchAt off = some op) (supported : ScalarLeaf op)
    (reported : Random.X86_64.accesses op v = some data)
    (reads : ∀ p, ObservedByte data false p → (scope s sha).protected p)
    (writes : ∀ p, ObservedByte data true p → Written s p)
    (noBranch : (step op v).rip = v.rip + BitVec.ofNat 64 op.len)
    (alive : (step op v).ms = none) (dir : (step op v).flags.df = v.flags.df) :
    wrapperFrames s sha v (step op v) [(v.rip, op, data)] ∧
      WrapperPlacement (s := s) sha (step op v) (off + op.len) := by
  obtain ⟨run, grants, frame⟩ := wrapper_step entry phase listed fit site decoded
    (.inl (.scalar supported)) reported reads writes
  refine ⟨⟨run, grants⟩, ⟨?_, alive, dir.trans phase.forward, frame⟩⟩
  rw [noBranch, phase.pc, BitVec.add_assoc, BitVec.ofNat_add]

theorem wrapper_no_data {s v : Cpu} {sha d a} {off : Nat} {op : Instr}
    (entry : Entry s sha d a) (phase : WrapperPlacement (s := s) sha v off)
    (listed : off ∈ offsets) (fit : off + op.len ≤ extent) (site : off < extent)
    (decoded : fetchAt off = some op) (supported : ScalarLeaf op)
    (reported : Random.X86_64.accesses op v = some [])
    (noBranch : (step op v).rip = v.rip + BitVec.ofNat 64 op.len)
    (alive : (step op v).ms = none) (dir : (step op v).flags.df = v.flags.df) :
    wrapperFrames s sha v (step op v) [(v.rip, op, [])] ∧
      WrapperPlacement (s := s) sha (step op v) (off + op.len) := by
  apply wrapper_linear entry phase listed fit site decoded supported reported
  · rintro p ⟨_, absent, _, _⟩
    exact (List.not_mem_nil absent).elim
  · rintro p ⟨_, absent, _, _⟩
    exact (List.not_mem_nil absent).elim
  · exact noBranch
  · exact alive
  · exact dir

theorem save_region {s : Cpu} {sha d a} (entry : Entry s sha d a) {n : Nat}
    (positive : 1 ≤ n) (within : n ≤ 6) :
    let r : Region := ⟨s.regs.rsp - BitVec.ofNat 64 (8 * n), 8⟩
    r.Valid ∧ ∀ p, r.Contains p → Written s p := by
  dsimp only
  have floor := entry.frameAvailable
  have ceiling := s.regs.rsp.isLt
  have precise : (s.regs.rsp - BitVec.ofNat 64 (8 * n)).toNat = s.regs.rsp.toNat - 8 * n := by
    have small : 8 * n < 2^64 := by omega
    have fits : (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
      omega
    rw [BitVec.toNat_sub_of_le fits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  refine ⟨?_, ?_⟩
  · change (s.regs.rsp - BitVec.ofNat 64 (8 * n)).toNat + 8 ≤ 2^64
    rw [precise]
    omega
  · intro p place
    refine ⟨stackBytes s, by simp, ?_⟩
    change (s.regs.rsp - BitVec.ofNat 64 (8 * n)).toNat ≤ p.toNat ∧
      p.toNat < (s.regs.rsp - BitVec.ofNat 64 (8 * n)).toNat + 8 at place
    rw [precise] at place
    change (s.regs.rsp - 728#64).toNat ≤ p.toNat ∧
      p.toNat < (s.regs.rsp - 728#64).toNat + 728
    rw [BitVec.toNat_sub_of_le (show (728#64).toNat ≤ s.regs.rsp.toNat from floor)]
    change s.regs.rsp.toNat - 728 ≤ p.toNat ∧ p.toNat < s.regs.rsp.toNat - 728 + 728
    omega

theorem retire_save {s v : Cpu} {sha d a} {off len n : Nat} (r : GPR)
    (entry : Entry s sha d a) (phase : WrapperPlacement (s := s) sha v off)
    (listed : off ∈ offsets) (fits : off + len ≤ extent) (site : off < extent)
    (decode : fetchAt off = some (save r len)) (positive : 1 ≤ n) (within : n ≤ 6)
    (location : v.regs.rsp - 8#64 = s.regs.rsp - BitVec.ofNat 64 (8 * n)) :
    wrapperFrames s sha v (step (save r len) v)
      [(s.rip + BitVec.ofNat 64 off, save r len, [⟨true, s.regs.rsp - BitVec.ofNat 64 (8*n), 8⟩])] ∧
      WrapperPlacement (s := s) sha (step (save r len) v) (off + len) := by
  let place : Region := ⟨s.regs.rsp - BitVec.ofNat 64 (8 * n), 8⟩
  have extent := save_region entry positive within
  have effect := step_save v phase.live r len
  rw [← phase.pc]
  apply wrapper_linear entry phase listed fits site decode ⟨.push r, rfl⟩
  · change some ([⟨true, v.regs.rsp - 8#64, 8⟩] : List DataAccess) = _
    rw [location]
  · rintro p ⟨access, present, mark, _⟩
    have eq := List.mem_singleton.mp present
    subst access
    cases mark
  · intro p write
    exact single_write_grant (s := s) (r := place) extent.1 extent.2 write
  · rw [effect]; rfl
  · rw [effect]; exact phase.live
  · rw [effect]

theorem retire_load_root {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    (phase : WrapperPlacement (s := s) sha v 20) (state : v.regs.r15 = scratch s) :
    wrapperFrames s sha v (step (loadWord .r12 .r15 8) v)
      [(s.rip + 20#64, loadWord .r12 .r15 8, [⟨false, rootAddress s, 8⟩])] ∧
      WrapperPlacement (s := s) sha (step (loadWord .r12 .r15 8) v) 24 := by
  have effect := step_loadWord v phase.live .r12 .r15 8
  rw [← phase.pc]
  apply wrapper_linear entry phase (by decide) (by decide) (by decide) (by decide +kernel)
    ⟨.mov .q (.reg .r12) (.mem { base := some .r15, disp := 8 }), rfl⟩
  · simp [Random.X86_64.accesses, Random.X86_64.selectSize, Hash.X86_64.accesses,
      loadWord, dataAccesses, operandAccess, Ea.addr, Ea.offset, Regs.get, state, rootAddress, Size.bytes]
  · intro p read
    exact single_read_grant (r := rootBytes s) entry (by simp [dataRegions]) read
  · rintro p ⟨access, present, mark, _⟩
    have eq := List.mem_singleton.mp present
    subst access
    cases mark
  · rw [effect]; rfl
  · rw [effect]; exact phase.live
  · rw [effect]

end Discv5.ChallengeNew.X86_64

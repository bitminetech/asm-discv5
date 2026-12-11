import ImportedProofs.Discv5RandomX86_64.Audit
import Proofs.Discv5CopyX86_64

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Discv5.Copy.X86_64 (copyBytes readBytes writeBytes iteration iterationExit)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem offset_next (base : Val) (i : Nat) :
    base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (1 + i) := by
  rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

def repeatEvents (pc dst src : Val) (n : Nat) : List Event :=
  (List.range n).map fun j => (pc, copyBytes, [⟨false, src + BitVec.ofNat 64 j, 1⟩,
    ⟨true, dst + BitVec.ofNat 64 j, 1⟩])

private theorem repeatEvents_succ (pc dst src : Val) (n : Nat) :
    repeatEvents pc dst src (n + 1) =
      (pc, copyBytes, [⟨false, src, 1⟩, ⟨true, dst, 1⟩]) ::
        repeatEvents pc (dst + 1) (src + 1) n := by
  rw [repeatEvents, repeatEvents, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp
  intro i _
  simp [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]

private theorem readBytes_frame (m : Mem) (dst src : Val) (value : BitVec 8) (n : Nat)
    (outside : ∀ i < n, src + BitVec.ofNat 64 i ≠ dst) :
    readBytes (m.write dst value) src n = readBytes m src n := by
  induction n generalizing src with
  | zero => rfl
  | succ n ih =>
    have first : src ≠ dst := by simpa using outside 0 (by omega)
    have tail (i : Nat) (inside : i < n) : src + 1#64 + BitVec.ofNat 64 i ≠ dst := by
      rw [offset_next]
      exact outside (1 + i) (by omega)
    unfold readBytes
    rw [Mem.read_write_ne _ _ _ _ first]
    exact congrArg (fun bytes => m.read src :: bytes) (ih (src + 1#64) tail)

private theorem repeat_owned {scope : BorrowScope} {pc src dst : Val}
    (code : ∀ j < 2, scope.protected (pc + BitVec.ofNat 64 j))
    (source : scope.protected src) (target : scope.exclusive dst) :
    Grant scope (pc, copyBytes, [⟨false, src, 1⟩, ⟨true, dst, 1⟩]) := by
  apply grant_event
  · rintro p ⟨j,hj,rfl⟩
    exact code j hj
  · rintro p ⟨a, member, direction, j, width, eq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change j < 1 at width
      have zero : j = 0 := Nat.lt_one_iff.mp width
      subst j
      have same : p = src := eq.trans (BitVec.add_zero src)
      exact same.symm ▸ source
    · contradiction
  · rintro p ⟨a, member, direction, j, width, eq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · contradiction
    · change j < 1 at width
      have zero : j = 0 := Nat.lt_one_iff.mp width
      subst j
      have same : p = dst := eq.trans (BitVec.add_zero dst)
      exact same.symm ▸ target

theorem audited_repeat {scope : BorrowScope} (base : Val) (s : Cpu) (n : Nat) (d : UInt32) (bound : n < 2 ^ 64)
    (loaded : Loaded base d s.mem) (live : s.ms = none) (forward : s.flags.df = false)
    (rip : s.rip = base + 158) (count : s.regs.rcx = BitVec.ofNat 64 n)
    (protectCode : ∀ i < n, ∀ j < extent, base + BitVec.ofNat 64 j ≠ s.regs.rdi + BitVec.ofNat 64 i)
    (separate : ∀ i < n, ∀ j < n, s.regs.rsi + BitVec.ofNat 64 j ≠ s.regs.rdi + BitVec.ofNat 64 i)
    (code : ∀ j < 2, scope.protected (base + 158#64 + BitVec.ofNat 64 j))
    (srcAllowed : ∀ j < n, scope.protected (s.regs.rsi + BitVec.ofNat 64 j))
    (dstAllowed : ∀ j < n, scope.exclusive (s.regs.rdi + BitVec.ofNat 64 j)) :
    let final :=
      { s with
        regs := {s.regs with
          rdi := s.regs.rdi + BitVec.ofNat 64 n
          rsi := s.regs.rsi + BitVec.ofNat 64 n
          rcx := 0}
        mem := writeBytes s.mem s.regs.rdi (readBytes s.mem s.regs.rsi n) }
    Path base d s (repeatEvents (base + 158) s.regs.rdi s.regs.rsi n) final ∧
      (∀ e ∈ repeatEvents (base + 158) s.regs.rdi s.regs.rsi n, Grant scope e) := by
  induction n generalizing s with
  | zero =>
    have zeroCount : s.regs.rcx = 0 := count
    constructor
    · simpa [repeatEvents, readBytes, writeBytes, ← zeroCount] using (Path.nil (base := base) (d := d) s)
    · simp [repeatEvents]
  | succ n ih =>
    have nonzero : s.regs.rcx ≠ 0 := by
      intro zero
      have reduce := congrArg BitVec.toNat (count.symm.trans zero)
      change (n + 1) % 2 ^ 64 = 0 at reduce
      rw [Nat.mod_eq_of_lt bound] at reduce
      omega
    let next : Cpu := {s with
      regs := {s.regs with rcx := s.regs.rcx - 1, rdi := s.regs.rdi + 1, rsi := s.regs.rsi + 1}
      mem := s.mem.write s.regs.rdi (s.mem.read s.regs.rsi)}
    have loadedNext : Loaded base d next.mem := by
      intro j hj
      change (s.mem.write s.regs.rdi (s.mem.read s.regs.rsi)).read _ = _
      rw [Mem.read_write_ne _ _ _ _ (by simpa using protectCode 0 (by omega) j hj)]
      exact loaded j hj
    have countNext : next.regs.rcx = BitVec.ofNat 64 n := by
      change s.regs.rcx - 1 = BitVec.ofNat 64 n
      rw [count, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have codeNext (i : Nat) (hi : i < n) (j : Nat) (hj : j < extent) :
        base + BitVec.ofNat 64 j ≠ next.regs.rdi + BitVec.ofNat 64 i := by
      change base + BitVec.ofNat 64 j ≠ s.regs.rdi + 1#64 + BitVec.ofNat 64 i
      rw [offset_next]
      exact protectCode (1 + i) (by omega) j hj
    have separateNext (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) :
        next.regs.rsi + BitVec.ofNat 64 j ≠ next.regs.rdi + BitVec.ofNat 64 i := by
      change s.regs.rsi + 1#64 + BitVec.ofNat 64 j ≠ s.regs.rdi + 1#64 + BitVec.ofNat 64 i
      rw [offset_next, offset_next]
      exact separate (1 + i) (by omega) (1 + j) (by omega)
    have newSrc (j : Nat) (inside : j < n) : scope.protected (next.regs.rsi + BitVec.ofNat 64 j) := by
      change scope.protected (s.regs.rsi + 1#64 + BitVec.ofNat 64 j)
      rw [offset_next]
      exact srcAllowed _ (by omega)
    have newDst (j : Nat) (inside : j < n) : scope.exclusive (next.regs.rdi + BitVec.ofNat 64 j) := by
      change scope.exclusive (s.regs.rdi + 1#64 + BitVec.ofNat 64 j)
      rw [offset_next]
      exact dstAllowed _ (by omega)
    obtain ⟨rest, allowed⟩ :=
      ih next (by omega) loadedNext live forward rip countNext codeNext separateNext newSrc newDst
    have fetched : fetch base d s = some copyBytes := by
      exact fetch_loaded base d s 158 copyBytes rip (by decide)
        (by rw [linked_image]; exact linked_transfer ..) (by decide) loaded
    let data : List DataAccess := [⟨false,s.regs.rsi,1⟩, ⟨true,s.regs.rdi,1⟩]
    have observation : accesses copyBytes s = some data := by
      unfold accesses
      rw [if_neg (show copyBytes ≠ selectSize from by decide +kernel)]
      simp only [Discv5.Hash.X86_64.accesses, copyBytes, if_neg nonzero, data]
    have result : Path base d s ((s.rip, copyBytes, data) ::
        repeatEvents (base + 158) next.regs.rdi next.regs.rsi n)
        {next with
          regs := {next.regs with
            rdi := next.regs.rdi + BitVec.ofNat 64 n
            rsi := next.regs.rsi + BitVec.ofNat 64 n
            rcx := 0}
          mem := writeBytes next.mem next.regs.rdi (readBytes next.mem next.regs.rsi n)} :=
      .cons live forward (Or.inl (.copy rfl)) fetched observation (iteration s live forward nonzero ▸ rest)
    have source : scope.protected s.regs.rsi := by
      have first := srcAllowed 0 (by omega)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using first
    have target : scope.exclusive s.regs.rdi := by
      have first := dstAllowed 0 (by omega)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using first
    have head := repeat_owned code source target
    have unchanged : readBytes next.mem next.regs.rsi n = readBytes s.mem next.regs.rsi n := by
      apply readBytes_frame
      intro i h
      change s.regs.rsi + 1#64 + BitVec.ofNat 64 i ≠ s.regs.rdi
      rw [offset_next]
      simpa using separate 0 (by omega) (1 + i) (by omega)
    have trace : (s.rip, copyBytes, data) =
        (base + 158#64, copyBytes, [⟨false, s.regs.rsi, 1⟩, ⟨true, s.regs.rdi, 1⟩]) := by
      rw [rip]
      rfl
    rw [trace, unchanged] at result
    rw [repeatEvents_succ]
    constructor
    · simpa [next, readBytes, writeBytes, BitVec.ofNat_add, BitVec.add_assoc,
        BitVec.add_comm 1#64] using result
    · intro event member
      rcases List.mem_cons.mp member with rfl | nextEvent
      · exact head
      · exact allowed _ nextEvent

theorem audited_repeat_exit {scope : BorrowScope} (base : Val) (d : UInt32) (s : Cpu)
    (loaded : Loaded base d s.mem) (live : s.ms = none) (forward : s.flags.df = false)
    (rip : s.rip = base + 158#64) (zero : s.regs.rcx = 0)
    (code : ∀ j < 2, scope.protected (base + 158#64 + BitVec.ofNat 64 j)) :
    Path base d s [(base + 158#64,copyBytes,[])] {s with rip := base + 160#64} ∧
      Audited scope [(base + 158#64,copyBytes,[])] := by
  have atInstr : fetch base d s = some copyBytes :=
    fetch_loaded base d s 158 copyBytes rip (by decide)
      (by rw [linked_image]; exact linked_transfer ..) (by decide) loaded
  have observation : accesses copyBytes s = some [] := by
    unfold accesses
    rw [if_neg (show copyBytes ≠ selectSize from by decide +kernel)]
    simp only [Discv5.Hash.X86_64.accesses, copyBytes, if_pos zero]
  have next : step copyBytes s = {s with rip := base + 160#64} := by
    rw [iterationExit s live zero, rip, BitVec.add_assoc]
    rfl
  constructor
  · rw [← rip]
    exact .cons live forward (Or.inl (.copy rfl)) atInstr observation (next.symm ▸ .nil _)
  · apply audited_cons
    · apply grant_event
      · rintro p ⟨j,h,rfl⟩
        exact code j h
      · rintro p ⟨_,h,_⟩
        cases h
      · rintro p ⟨_,h,_⟩
        cases h
    · simp [Audited]

end Discv5.Random.X86_64

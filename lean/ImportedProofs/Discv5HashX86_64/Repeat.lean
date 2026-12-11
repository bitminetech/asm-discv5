import ImportedProofs.Discv5HashX86_64.Setup

namespace Discv5.Hash.X86_64

open X86
open Discv5.Copy.X86_64 (Observation observe copyBytes readBytes writeBytes iteration iterationExit)

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

inductive Observed (base : Val) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Observed base s [] s
  | next {s out : Cpu} {i : Instr} {events : List Observation}
      (live : s.ms = none) (fetched : fetch base s = some i)
      (tail : Observed base (step i s) events out) :
      Observed base s (observe s i :: events) out

theorem Observed.append {base : Val} {s mid out : Cpu} {before after : List Observation}
    (head : Observed base s before mid) (tail : Observed base mid after out) :
    Observed base s (before ++ after) out := by
  induction head with
  | done => exact tail
  | next live fetched _ ih => exact .next live fetched (ih tail)

def repeatTrace (pc dst src : Val) (n : Nat) : List Observation :=
  (List.range n).map fun i => ⟨pc, 2, some (src + BitVec.ofNat 64 i, 1), some (dst + BitVec.ofNat 64 i)⟩

private theorem offset_next (base : Val) (i : Nat) :
    base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (1 + i) := by
  rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

private theorem repeatTrace_succ (pc dst src : Val) (n : Nat) :
    repeatTrace pc dst src (n + 1) =
      ⟨pc, 2, some (src, 1), some dst⟩ :: repeatTrace pc (dst + 1) (src + 1) n := by
  rw [repeatTrace, repeatTrace, List.range_succ_eq_map, List.map_cons, List.map_map]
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

private theorem loaded_after_write {base dst : Val} {m : Mem} {value : BitVec 8}
    {sha keccak : UInt32} (before : imageLoaded base m sha keccak)
    (outside : ∀ i < extent, base + BitVec.ofNat 64 i ≠ dst) :
    imageLoaded base (m.write dst value) sha keccak := by
  unfold imageLoaded readImage at before ⊢
  rw [← before]
  congr 1
  apply List.map_congr_left
  intro i h
  rw [Mem.read_write_ne _ _ _ _ (outside i (List.mem_range.mp h))]

theorem fetched_repeat (base : Val) (s : Cpu) (n : Nat) (sha keccak : UInt32) (bound : n < 2 ^ 64)
    (loaded : imageLoaded base s.mem sha keccak) (live : s.ms = none) (forward : s.flags.df = false)
    (rip : s.rip = base + 56) (count : s.regs.rcx = BitVec.ofNat 64 n)
    (protectCode : ∀ i < n, ∀ j < extent, base + BitVec.ofNat 64 j ≠ s.regs.rdi + BitVec.ofNat 64 i)
    (separate : ∀ i < n, ∀ j < n, s.regs.rsi + BitVec.ofNat 64 j ≠ s.regs.rdi + BitVec.ofNat 64 i) :
    let final :=
      { s with
        regs := {s.regs with
          rdi := s.regs.rdi + BitVec.ofNat 64 n
          rsi := s.regs.rsi + BitVec.ofNat 64 n
          rcx := 0}
        mem := writeBytes s.mem s.regs.rdi (readBytes s.mem s.regs.rsi n) }
    Observed base s (repeatTrace (base + 56) s.regs.rdi s.regs.rsi n) final := by
  induction n generalizing s with
  | zero =>
    have zeroCount : s.regs.rcx = 0 := count
    simpa [repeatTrace, readBytes, writeBytes, ← zeroCount] using (Observed.done (base := base) s)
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
    have loadedNext : imageLoaded base next.mem sha keccak :=
      loaded_after_write loaded (fun j hj => by simpa using protectCode 0 (by omega) j hj)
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
    have rest := ih next (by omega) loadedNext live forward rip countNext codeNext separateNext
    have fetched : fetch base s = some copyBytes := by
      rw [fetched_at (offset := 56) (by decide) (by decide) rip loaded, image_repeat]
    have result : Observed base s (observe s copyBytes :: repeatTrace (base + 56) next.regs.rdi next.regs.rsi n)
        {next with
          regs := {next.regs with
            rdi := next.regs.rdi + BitVec.ofNat 64 n
            rsi := next.regs.rsi + BitVec.ofNat 64 n
            rcx := 0}
          mem := writeBytes next.mem next.regs.rdi (readBytes next.mem next.regs.rsi n)} :=
      .next live fetched (iteration s live forward nonzero ▸ rest)
    have trace : observe s copyBytes = ⟨base + 56, 2, some (s.regs.rsi, 1), some s.regs.rdi⟩ := by
      simp only [observe, copyBytes, rip, if_neg nonzero]
    have unchanged : readBytes next.mem next.regs.rsi n = readBytes s.mem next.regs.rsi n := by
      apply readBytes_frame
      intro i h
      change s.regs.rsi + 1#64 + BitVec.ofNat 64 i ≠ s.regs.rdi
      rw [offset_next]
      simpa using separate 0 (by omega) (1 + i) (by omega)
    rw [trace, unchanged] at result
    rw [repeatTrace_succ]
    simpa [next, readBytes, writeBytes, BitVec.ofNat_add, BitVec.add_assoc,
      BitVec.add_comm 1#64] using result

theorem fetched_repeat_exit (base : Val) (s : Cpu) (sha keccak : UInt32)
    (loaded : imageLoaded base s.mem sha keccak) (live : s.ms = none)
    (rip : s.rip = base + 56) (zero : s.regs.rcx = 0) :
    Observed base s [⟨base + 56, 2, none, none⟩] {s with rip := base + 58} := by
  have fetched : fetch base s = some copyBytes := by
    rw [fetched_at (offset := 56) (by decide) (by decide) rip loaded, image_repeat]
  have next : step copyBytes s = {s with rip := base + 58} := by
    rw [iterationExit s live zero, rip, BitVec.add_assoc]
    rfl
  have trace : observe s copyBytes = ⟨base + 56, 2, none, none⟩ := by
    simp only [observe, copyBytes, rip, if_pos zero]
  exact trace ▸ Observed.next live fetched (next.symm ▸ Observed.done _)

end Discv5.Hash.X86_64

import Proofs.Discv5ShellOpenARM64MacOSSockaddrEntry

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellSockaddr (sockaddr)
open Discv5.ShellSockaddr.ARM64 (Within)

omit host in
private theorem childWriteMemoryRead (u : State) (p : Address) (n : Nat)
    (readable : u.mem.canRead p n = true) :
    (Discv5.ShellSockaddr.ARM64.MacOS.nativeMemory u).canRead p n = true := by
  open Discv5.ShellSockaddr.ARM64 in
  have clear : (Discv5.ShellSockaddr.ARM64.cleared u).mem.canRead p n = true := by
    change (_ : Memory).canRead p n = true
    repeat apply word_readable
    exact readable
  unfold Discv5.ShellSockaddr.ARM64.MacOS.nativeMemory
  split
  · unfold Discv5.ShellSockaddr.ARM64.MacOS.v4Memory
    change (((_ : Memory).write32 _ _).canRead p n) = true
    unfold Memory.write32 Memory.write16
    repeat apply Discv5.Model.NodeRemove.ARM64.write8_canRead
    exact readable
  · split
    · unfold Discv5.ShellSockaddr.ARM64.MacOS.v6Memory
      split
      · repeat apply word_readable
        unfold Discv5.ShellSockaddr.ARM64.MacOS.v6Header Memory.write16
        repeat apply Discv5.Model.NodeRemove.ARM64.write8_canRead
        exact readable
      · unfold Discv5.ShellSockaddr.ARM64.MacOS.v6Header Memory.write32 Memory.write16
        repeat apply Discv5.Model.NodeRemove.ARM64.write8_canRead
        exact readable
    · exact clear

structure SockaddrInput (s u : State) (ep : UDPEndpoint) : Prop where
  pc : u.pc = sockaddrBase s.pc
  link : continuation u = pcAt s.pc 49
  source : u.readReg64 .x0 = (input s).base
  tag : u.readReg64 .x1 = (family ep).toBitVec
  dest : u.readReg64 .x2 = (scratch s).address

theorem sockaddrFrame (e : Entry ep s) (w : Working s u v) (args : SockaddrInput s u ep)
    {events} (run : Discv5.ShellSockaddr.ARM64.Completed .macos u.pc (continuation u) u events z) :
    Working s z v ∧ z.pc = pcAt s.pc 49 ∧ z.readReg64 (.gpr 22) = u.readReg64 (.gpr 22) ∧
      z.readReg64 (.gpr 24) = u.readReg64 (.gpr 24) := by
  have entry := socketEntry e w args.pc args.link args.source args.dest
  have ret := ARM64.MacOS.discv5_shell_sockaddr.equal.abi _ _ _ entry run
  obtain ⟨live, exit, stack, preserved⟩ := ret
  obtain ⟨_, outside, perms⟩ := ARM64.MacOS.discv5_shell_sockaddr.equal.memorySafety _ _ _ entry run
  unfold Discv5.ShellSockaddr.ARM64.output at outside
  rw [args.dest] at outside
  have same (a) (apart : ¬ (frame s).Contains a) : z.mem.cells a = u.mem.cells a := by
    apply outside
    rintro ⟨k, fit, rfl⟩
    exact apart (local_span e (off := 64) (width := 32) (by decide) k fit)
  have stable : Frame s z := by
    refine w.frame.trans ?_ perms ?_
    · intro a apart
      exact same a (fun inside => apart ⟨frame s, by simp [writableRegions, callerWrites], inside⟩)
    · intro p count grant
      rw [(Discv5.ShellSockaddr.ARM64.MacOS.complete entry run).written]
      exact childWriteMemoryRead u p count grant
  have saved : Saved s z := by
    apply saved_after w.saved
    intro k fit
    exact outside _ (saved_not_scratch (off := 64) (width := 32) fit (by decide) (by decide))
  exact ⟨w.stackOnly e stable saved same (live.trans w.running.symm) stack
    (preserved 19 (by decide) (by decide) (by decide) (by decide) (by decide))
    (preserved 20 (by decide) (by decide) (by decide) (by decide) (by decide))
    (preserved 21 (by decide) (by decide) (by decide) (by decide) (by decide)),
    exit.trans args.link, preserved 22 (by decide) (by decide) (by decide) (by decide) (by decide),
    preserved 24 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

def Destination (s z : State) (ep : UDPEndpoint) : Prop :=
  z.readReg64 .x0 = BitVec.ofNat 64 (bindBytes .macos ep).length ∧
    ((List.range (bindBytes .macos ep).length).map fun i =>
      UInt8.ofBitVec (z.mem.read8 ((scratch s).address + BitVec.ofNat 64 i))) = bindBytes .macos ep

theorem socketDestination (e : Entry ep s) (w : Working s u v) (args : SockaddrInput s u ep)
    {events} (run : Discv5.ShellSockaddr.ARM64.Completed .macos u.pc (continuation u) u events z) :
    Destination s z ep := by
  have entry := socketEntry e w args.pc args.link args.source args.dest
  have result := ARM64.MacOS.discv5_shell_sockaddr.equal.reference _ _ _ _ entry
    (inputPreserved e w.frame args.source) run
  have fam : UInt64.ofNat (u.readReg64 .x1).toNat = family ep := by
    rw [args.tag]; exact UInt64.ofNat_toNat
  unfold Discv5.ShellSockaddr.ARM64.Result Discv5.ShellSockaddr.ARM64.family
    Discv5.ShellSockaddr.ARM64.output at result
  rw [fam, args.dest] at result
  let layout := sockaddr .macos (family ep) ep
  have small : layout.length ≤ 32 := by
    unfold layout
    cases ep <;> exact of_decide_eq_true rfl
  have count : (bindBytes .macos ep).length = layout.length := by
    unfold bindBytes
    rw [List.length_take, Discv5.ShellSockaddr.sockaddr_length]
    exact Nat.min_eq_left small
  unfold Destination
  rw [count]
  refine ⟨result.1, ?_⟩
  change _ = ((List.range 32).map layout.byte).take layout.length
  rw [← List.map_take, List.take_range, Nat.min_eq_left small]
  apply List.map_congr_left
  intro i hi
  rw [result.2 i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) small)]
  rfl

theorem socketAdapter (e : Entry ep s) (w : Working s u v) (args : SockaddrInput s u ep)
    (native : Environment) :
    ∃ z, Path s native u z v 49 24 ∧ Destination s z ep ∧
      z.readReg64 (.gpr 22) = u.readReg64 (.gpr 22) ∧
      z.readReg64 (.gpr 24) = u.readReg64 (.gpr 24) := by
  have entry := socketEntry e w args.pc args.link args.source args.dest
  obtain ⟨z, trace, run, len, _⟩ := ARM64.MacOS.discv5_shell_sockaddr.equal.termination _ entry
  obtain ⟨after, pos, keep⟩ := sockaddrFrame e w args run
  have live : u.pc ≠ continuation s := by
    rw [args.pc]
    exact childLive e (sockaddrCode s) (by simp [executableRegions])
  have read : ReadLoan s u (u.readReg64 .x0) 32 := by
    rw [args.source]
    have loan := read_loan e w.frame (r := input s) (by simp [readableRegions, protectedData])
      (off := 0) (width := 32) (of_decide_eq_true rfl)
    simpa only [BitVec.add_zero] using loan
  have write : WriteLoan s u (u.readReg64 .x2) 32 := by
    rw [args.dest]
    exact local_write_loan e w.frame (off := 64) (by decide)
  have shape : SocketShape (layout s) u := by
    have tagEq : (layout s).tag = (family ep).toBitVec := tag_value e (.refl s)
    refine ⟨args.source, args.dest, args.tag.trans tagEq.symm, ?_⟩
    change u.mem.read64 (u.readReg64 .x0 + 8#64) = _
    rw [args.source, tag_value e w.frame, tagEq]
  have exec := Guided.sockaddr (c := native) args.pc live args.link w.stack entry read write shape run (.done _)
  exact ⟨z, ⟨after, pos, _, exec, by simp [len]⟩, socketDestination e w args run, keep⟩

end Discv5.ShellOpen.ARM64.MacOS

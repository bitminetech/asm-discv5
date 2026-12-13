import Proofs.Discv5ShellReceiveARM64WindowsPublic
import Proofs.Discv5ShellReceiveARM64LinuxPublicEndpoint

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellEndpoint.ARM64 (continuation)
open Discv5.ShellReceive.ARM64.Linux
  (MemoryView PublicView Visible Visible.subspan observe_pc supported_public public_observation)
open Discv5.ShellNow.ARM64.System
  (Completion saved importedCall addressLoaded pageLoaded atThunk callerReady winAllocated resumed
    epilogueState summary trace_public execute)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private theorem endpoint_public_mirror {h : Address → Prop} {entry s t u : State}
    {trace : List Discv5.ShellSockaddr.ARM64.Observation}
    (checked : Discv5.ShellEndpoint.ARM64.Entry .windows entry)
    (run : Discv5.ShellEndpoint.ARM64.Completed .windows entry.pc (continuation entry) s trace t)
    (loaded : Discv5.ShellEndpoint.ARM64.ImageLoaded .windows entry.pc s.mem)
    (safe : ∀ o ∈ trace, Discv5.ShellEndpoint.ARM64.Granted entry o)
    (code : Visible h entry.pc 136)
    (input : Visible h (Discv5.ShellEndpoint.ARM64.input entry) 24)
    (same : PublicView h s u) :
    ∃ v, Discv5.ShellEndpoint.ARM64.Completed .windows entry.pc (continuation entry) u trace v ∧
      PublicView h t v := by
  induction run generalizing u with
  | returned atReturn =>
    exact ⟨u, .returned (same.pc.symm.trans atReturn), same⟩
  | @next current final rest ins live inside fetch steps ih =>
    have granted := safe (Discv5.ShellSockaddr.ARM64.observe ins current) (by simp)
    have kind := endpoint_site checked.codeValid loaded fetch granted
    have visible : Visible h current.pc 4 := by
      rw [← observe_pc ins current]
      exact code.subspan granted.1
    have fetched := (same.2.fetch _ visible).symm.trans fetch
    rw [same.pc] at fetched
    have next := supported_public (Discv5.ShellEndpoint.ARM64.program .windows entry.pc) _ _ ins same kind
      (fun a n read => input.subspan (granted.2.2.1 a n read).1)
    obtain ⟨v, tail, after⟩ := ih (endpoint_image_step checked loaded granted kind)
      (fun o member => safe o (by simp [member])) next
    refine ⟨v, ?_, after⟩
    rw [public_observation same ins]
    exact .next (by rw [same.replace]; exact live)
      (fun eq => inside (same.pc.trans eq)) fetched tail

theorem endpoint_public {h : Address → Prop} {s t u v : State} {trace other : List Discv5.ShellSockaddr.ARM64.Observation}
    (checked : Discv5.ShellEndpoint.ARM64.Entry .windows s)
    (left : Discv5.ShellEndpoint.ARM64.Completed .windows s.pc (continuation s) s trace t)
    (right : Discv5.ShellEndpoint.ARM64.Completed .windows u.pc (continuation u) u other v)
    (code : Visible h s.pc 136) (input : Visible h (Discv5.ShellEndpoint.ARM64.input s) 24)
    (same : PublicView h s u) :
    trace = other ∧ PublicView h t v := by
  have safe := ((Discv5.ShellEndpoint.ARM64.prove .windows).memorySafety s t trace checked left).1
  obtain ⟨w, mirrored, after⟩ := endpoint_public_mirror checked left checked.imageLoaded safe code input same
  have link : continuation s = continuation u := same.link
  rw [← same.pc, ← link] at right
  obtain ⟨rfl, eq⟩ := mirrored.unique right
  exact ⟨eq, after⟩

private theorem writeSaved_public {h m n} (same : MemoryView h m n)
    (base : Address) (bytes : List (BitVec 8)) :
    MemoryView h (m.writeBytes base bytes) (n.writeBytes base bytes) := by
  induction bytes generalizing m n base with
  | nil => exact same
  | cons head more ih =>
    exact ih (same.write8 _ _ _ (.inl rfl)) _

private theorem savedBytes_override (s : State) (m : Memory) (pairs : Nat) :
    Discv5.Bucket.ARM64.savedBytes (s.setMem m) pairs = Discv5.Bucket.ARM64.savedBytes s pairs := by
  induction pairs with
  | zero => rfl
  | succ pairs ih =>
      simp only [Discv5.Bucket.ARM64.savedBytes, ih,
        Discv5.ShellReceive.ARM64.Linux.override_readReg64]

private theorem clock_final_memory (s : State) (api : Address) (c : Completion)
    (e : Discv5.ShellNow.ARM64.System.Entry .windows api s) :
    (epilogueState .windows api c s).mem = Discv5.ShellNow.ARM64.System.restoreMem .windows s c.value := by
  have started := (Discv5.ShellNow.ARM64.System.starting c e).memory
  exact started

private theorem setMem_twice (s : State) (m n : Memory) :
    (s.setMem m).setMem n = s.setMem n := rfl

private theorem clock_saved_overwrite (s : State) (m : Memory) :
    saved (s.setMem m) 4 =
      (saved s 4).setMem (m.writeBytes (Discv5.ShellNow.ARM64.System.stack s)
        (Discv5.Bucket.ARM64.savedBytes s 4)) := by
  open Discv5.ShellNow.ARM64.System in
  simp only [saved, stack, savedBytes_override, Discv5.ShellReceive.ARM64.Linux.override_mem,
    Discv5.ShellReceive.ARM64.Linux.override_writeReg64, Discv5.ShellReceive.ARM64.Linux.override_setPC,
    Discv5.ShellReceive.ARM64.Linux.override_pc, setMem_twice]
  rfl

private theorem clock_call_overwrite (s : State) (m : Memory) (api : Address) :
    importedCall .windows api (s.setMem m) (atThunk .windows (s.setMem m)) =
      (importedCall .windows api s (atThunk .windows s)).setMem
        (m.writeBytes (Discv5.ShellNow.ARM64.System.stack s) (Discv5.Bucket.ARM64.savedBytes s 4)) := by
  open Discv5.ShellNow.ARM64.System in
  simp only [importedCall, addressLoaded, pageLoaded, atThunk, callerReady, winAllocated,
    clock_saved_overwrite, output, stack, Discv5.ShellReceive.ARM64.Linux.override_writeReg64,
    Discv5.ShellReceive.ARM64.Linux.override_advance, Discv5.ShellReceive.ARM64.Linux.override_readReg64,
    Discv5.ShellReceive.ARM64.Linux.override_pc, Discv5.ShellReceive.ARM64.Linux.override_setPC]
  rfl

private theorem clock_completion_overwrite (s : State) (m : Memory) (c : Completion) :
    c.stateFor .windows (s.setMem m) =
      (c.stateFor .windows s).setMem (m.write64 (s.readReg64 .x0) c.value) := rfl

private theorem clock_epilogue_overwrite (s u : State) (m n : Memory) (value : Address) :
    let finish (x y : State) := Discv5.ShellNow.ARM64.System.returned x
      (Discv5.ShellNow.ARM64.System.popPair x (Discv5.ShellNow.ARM64.System.popPair x
        (Discv5.ShellNow.ARM64.System.popPair x
          (Discv5.ShellNow.ARM64.System.winSummary x y value) 3) 2) 1)
    (finish (s.setMem m) (u.setMem n)).setMem Memory.empty = (finish s u).setMem Memory.empty := by
  open Discv5.ShellNow.ARM64.System in
  simp only [returned, popFinal, popPair, winSummary, winQuotient, winDenominator,
    winLoad, stack, Discv5.ShellNow.ARM64.System.continuation, setMem_twice,
    Discv5.ShellReceive.ARM64.Linux.override_writeReg64, Discv5.ShellReceive.ARM64.Linux.override_advance,
    Discv5.ShellReceive.ARM64.Linux.override_readReg64, Discv5.ShellReceive.ARM64.Linux.override_pc,
    Discv5.ShellReceive.ARM64.Linux.override_setPC]
  rfl

private theorem clock_final_nonmemory (s : State) (m : Memory) (api : Address) (c : Completion) :
    (epilogueState .windows api c (s.setMem m)).setMem Memory.empty =
      (epilogueState .windows api c s).setMem Memory.empty := by
  unfold epilogueState summary resumed
  rw [clock_call_overwrite, clock_completion_overwrite]
  exact clock_epilogue_overwrite _ _ _ _ _

private theorem clock_result_public {h s t} (same : PublicView h s t)
    (api : Address) (c : Completion)
    (left : Discv5.ShellNow.ARM64.System.Entry .windows api s)
    (right : Discv5.ShellNow.ARM64.System.Entry .windows api t) :
    PublicView h (epilogueState .windows api c s) (epilogueState .windows api c t) := by
  constructor
  · rw [same.replace, clock_final_nonmemory]
  · rw [clock_final_memory _ _ _ left, clock_final_memory _ _ _ right]
    have mem := same.2
    rw [same.replace]
    open Discv5.ShellNow.ARM64.System in
    simp only [restoreMem, saveMem, savedBytes_override, output, stack,
      Discv5.ShellReceive.ARM64.Linux.override_mem]
    exact (writeSaved_public mem _ _).write64 _ _

theorem clock_public {h s t u v api trace other} (c : Completion)
    (leftEntry : Discv5.ShellNow.ARM64.System.Entry .windows api s)
    (rightEntry : Discv5.ShellNow.ARM64.System.Entry .windows api u)
    (left : Discv5.ShellNow.ARM64.System.Returned .windows s.pc api (continuation s) c s trace t)
    (right : Discv5.ShellNow.ARM64.System.Returned .windows u.pc api (continuation u) c u other v)
    (same : PublicView h s u) : trace = other ∧ PublicView h t v := by
  obtain ⟨rfl, rfl⟩ := left.unique (execute c leftEntry)
  obtain ⟨rfl, rfl⟩ := right.unique (execute c rightEntry)
  exact ⟨trace_public ⟨same.pc, same.sp, same.link, rfl⟩, clock_result_public same api c leftEntry rightEntry⟩

end Discv5.ShellReceive.ARM64.Windows

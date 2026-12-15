import Proofs.Discv5ShellReceiveMacOSX86Peer

namespace Discv5.ShellReceive.MacOS.X86_64.Clock
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.MacOS
open Discv5.ShellSend.X86_64.Linux (patchMemory patch_readN)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 4096

private def access (e : Observation) : Access := ⟨e.pc, e.width, e.read, e.write⟩

private theorem decoded_form (encoded : List UInt8) (ins : Instr)
    (decoded : decode encoded = some ins) :
    LocalForm ins.op ∧ ∀ state : Cpu,
      access (Discv5.ShellNow.X86_64.MacOS.observe state ins) =
        Discv5.ShellReceive.MacOS.X86_64.observe state ins := by
  unfold decode at decoded
  split at decoded <;> cases decoded <;> exact ⟨by constructor, fun _ => rfl⟩

private theorem decoded_observation_patch (s : Cpu) (ins : Instr) (encoded : List UInt8)
    (decoded : decode encoded = some ins) (address : Val) (byte : BitVec 8) :
    Discv5.ShellNow.X86_64.MacOS.observe (patch s address byte) ins =
      Discv5.ShellNow.X86_64.MacOS.observe s ins := by
  unfold decode at decoded
  split at decoded <;> cases decoded <;> rfl

private theorem clock_fetch_patch (s : Cpu) (len : Nat) (address : Val) (byte : BitVec 8)
    (outside : ∀ i < len, s.rip + BitVec.ofNat 64 i ≠ address) :
    Discv5.ShellNow.X86_64.MacOS.fetch (patch s address byte) len =
      Discv5.ShellNow.X86_64.MacOS.fetch s len := by
  unfold Discv5.ShellNow.X86_64.MacOS.fetch
  apply List.map_congr_left
  intro i listed
  exact congrArg (fun b : BitVec 8 => UInt8.ofNat b.toNat)
    (Discv5.ShellSend.X86_64.Linux.patch_outside _ _ _ _ (outside i (List.mem_range.mp listed)))

private theorem native_patch (s : Cpu) (c : Completion) (address : Val) (byte : BitVec 8)
    (outside : ∀ i < 8, address ≠ s.regs.rsp + BitVec.ofNat 64 i) :
    c.finish (patch s address byte) = patch (c.finish s) address byte := by
  have saved : (patchMemory s.mem address byte).readN s.regs.rsp 8 = s.mem.readN s.regs.rsp 8 :=
    patch_readN _ _ _ _ _ outside
  simp [Completion.finish, patch, Mem.readSize, Size.bytes, saved]

private theorem append_replay {api stop : Val} {c : Completion} {s t u : Cpu} {first last : List Observation}
    (a : Replay api stop c s first t) (b : Replay api stop c t last u) :
    Replay api stop c s (first ++ last) u := by
  induction a with
  | done => exact b
  | instruction i live running outside fetched retired tail ih =>
    exact .instruction i live running outside fetched retired (ih b)
  | clock live atAPI running clockArg tail ih =>
    exact .clock live atAPI running clockArg (ih b)

private theorem replay_patch_from {g : Grants} {api : Val} {c : Completion}
    {start s t : Cpu} {earlier trace : List Observation}
    (entry : Entry g api start) (address : Val) (byte : BitVec 8) (outside : Peer start address)
    (pre : Replay api (continuation start) c start earlier s)
    (run : Replay api (continuation start) c s trace t)
    (granted : ∀ e ∈ trace, Granted g api start e) :
    Replay api (continuation start) c (patch s address byte) trace (patch t address byte) := by
  induction run generalizing earlier with
  | done => exact .done _
  | @instruction s u t remaining i live running outsideAPI fetched retired tail ih =>
    have permission := granted _ (List.mem_cons_self ..)
    obtain ⟨form, agrees⟩ := decoded_form _ _ fetched
    have geometry := observe_geometry s i
    have samePC : (Discv5.ShellNow.X86_64.MacOS.observe s i).pc = s.rip :=
      (congrArg Access.pc (agrees s)).trans geometry.1
    have sameWidth : (Discv5.ShellNow.X86_64.MacOS.observe s i).width = i.len :=
      (congrArg Access.width (agrees s)).trans geometry.2
    have notCall : (Discv5.ShellNow.X86_64.MacOS.observe s i).call = false := by
      unfold Discv5.ShellNow.X86_64.MacOS.observe
      split <;> rfl
    have awayCode (j : Nat) (fit : j < i.len) : s.rip + BitVec.ofNat 64 j ≠ address := by
      intro eq
      have width : j < (Discv5.ShellNow.X86_64.MacOS.observe s i).width := by rwa [sameWidth]
      have owned := (permission.2.1 notCall j width).1
      rw [samePC, eq] at owned
      exact outside.1 owned
    have awayRead : ReadOutside address (Discv5.ShellReceive.MacOS.X86_64.observe s i) := by
      rw [← agrees s]
      intro p n loc j fit eq
      have owned := (permission.2.2.1 p n loc j fit).1
      rw [← eq] at owned
      exact owned.elim outside.2.2.1 (Or.elim · outside.2.2.2 outside.2.1)
    have awayWrite : WriteOutside address (Discv5.ShellReceive.MacOS.X86_64.observe s i) := by
      rw [← agrees s]
      intro p n loc j fit eq
      exact outside.2.2.1 (eq ▸ (permission.2.2.2 p n loc j fit).1)
    have nextPre := append_replay pre (Replay.instruction i live running outsideAPI fetched retired (.done u))
    have recRun := ih nextPre (fun e member => granted e (List.mem_cons_of_mem _ member))
    have retiredPatch : step i (patch s address byte) = patch u address byte :=
      (local_form_peer s i address byte form live awayRead awayWrite).2.trans (congrArg (fun q => patch q address byte) retired)
    have fetchedPatch : decode (Discv5.ShellNow.X86_64.MacOS.fetch (patch s address byte) i.len) = some i := by
      rw [clock_fetch_patch s i.len address byte awayCode]
      exact fetched
    have exec := Replay.instruction (s := patch s address byte) i live running outsideAPI fetchedPatch retiredPatch recRun
    rwa [decoded_observation_patch s i _ fetched address byte] at exec
  | @clock s t remaining live atAPI running clockArg tail ih =>
    have exactAPI := clock_at_api entry pre atAPI
    have away (j : Nat) (fit : j < 8) : address ≠ s.regs.rsp + BitVec.ofNat 64 j := by
      intro eq
      apply outside.2.2.1
      rw [eq, exactAPI, called_sp]
      exact Discv5.ENREndpoint.X86_64.region_offset _ entry.frameValid j (by change j < 16; omega)
    have nextPre := append_replay pre (Replay.clock live atAPI running clockArg (.done (c.finish s)))
    have recRun := ih nextPre (fun e member => granted e (List.mem_cons_of_mem _ member))
    rw [← native_patch s c address byte away] at recRun
    exact Replay.clock (s := patch s address byte) live atAPI running clockArg recRun

theorem prefix_patch {g : Grants} {api : Val} {c : Completion} {initial mid : Cpu}
    (entry : Entry g api initial) (address : Val) (byte : BitVec 8) (away : Peer initial address)
    {trace : List Observation}
    (partialRun : Replay api (continuation initial) c initial trace mid) :
    Replay api (continuation initial) c (patch initial address byte) trace (patch mid address byte) := by
  let child := _root_.X86_64.MacOS.discv5_shell_now.equal
  obtain ⟨final, full, complete, _, _⟩ := child.termination g api c initial entry
  have permission := (child.memorySafety g api c initial final full entry complete).1
  obtain ⟨rest, same, _⟩ := clock_prefix partialRun complete.1 complete.2
  apply replay_patch_from entry address byte away (.done initial) partialRun
  intro event member
  apply permission
  rw [same]
  exact List.mem_append_left rest member

end Discv5.ShellReceive.MacOS.X86_64.Clock

import Proofs.Discv5ShellCloseX86_64LinuxFacts
import Proofs.Discv5ShellCloseX86_64LinuxPeerMemory

namespace Discv5.ShellClose.X86_64.Linux

open X86 Discv5.Baseline Discv5.ShellClose.Linux

set_option linter.unusedSimpArgs false

private theorem slots :
    ∀ i : Slot, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
  decide +kernel

private theorem patch_step {g : Grants} {owned : Option Socket} {table : DescriptorTable} {entry s : Cpu}
    {a : Val} (byte : BitVec 8) (peer : Peer g entry a) (i : Slot) (ins : Instr)
    (code : instruction i = .user ins) (live : s.ms = none)
    (grant : Granted g entry owned table (userEvent s i)) :
    step ins (patch s a byte) = patch (step ins s) a byte := by
  have readable (address : Val) (read : (userEvent s i).read = some (address, 8)) :
      ∀ j < 8, a ≠ address + BitVec.ofNat 64 j := by
    intro j fits same
    have inside := (grant.2.1 address 8 read j fits).1
    rcases inside with ctx | ret
    · exact peer.2.1 (same ▸ socket_subset ctx)
    · exact peer.2.2.1 (same ▸ ret)
  have writable (address : Val) (write : (userEvent s i).write = some (address, 8)) :
      ∀ j < 8, a ≠ address + BitVec.ofNat 64 j := by
    intro j fits same
    exact peer.2.1 (same ▸ socket_subset (grant.2.2.1 address 8 write j fits).1)
  rcases slots i with same | same | same | same | same | same | same | same | same <;> subst i
  all_goals cases code
  · rw [load_effect s live, load_effect (patch s a byte) live]
    have word := patch_readN s.mem a s.regs.rdi byte 8 (readable _ rfl)
    simp only [loadedSocket, found, patch, Mem.readSize, Size.bytes, word]
  · rw [test_effect s live, test_effect (patch s a byte) live]
    rfl
  · simp [step, Cpu.stopped, live, patch, Cpu.setRipChecked, Cpu.setRip, Cpu.halt]
    split <;> try rfl
    split <;> rfl
  · rw [clear_effect s live, clear_effect (patch s a byte) live]
    have memory := patch_writeN s.mem a s.regs.rdi closed byte 8 (writable _ rfl)
    simp only [clearedSocket, patch, Mem.writeSize, Size.bytes, memory]
  · rw [move_effect s live, move_effect (patch s a byte) live]
    rfl
  · rw [number_effect s live, number_effect (patch s a byte) live]
    rfl
  · rw [zero_effect s live, zero_effect (patch s a byte) live]
    rfl
  · have word := patch_readN s.mem a s.regs.rsp byte 8 (readable _ rfl)
    simp [step, Cpu.stopped, live, patch, Cpu.setRipChecked, Cpu.setRip, Cpu.halt, Cpu.readMem, Regs.get, Mem.readSize, Size.bytes, word]
    split <;> rfl

private theorem patch_fetch {g : Grants} {initial s : Cpu} {a : Val} {byte : BitVec 8}
    {p : Val} {w : Nat} (peer : Peer g initial a) (here : s.rip = p)
    (inside : ∀ j < w, (text initial.rip).Contains (p + BitVec.ofNat 64 j)) :
    fetch (patch s a byte) w = fetch s w := by
  refine List.map_congr_left (fun j member => ?_)
  have notPeer : s.rip + BitVec.ofNat 64 j ≠ a := by
    intro same
    apply peer.1
    exact same ▸ (here.symm ▸ inside j (List.mem_range.mp member))
  rw [show (patch s a byte).rip = s.rip from rfl]
  rw [show ((patch s a byte).mem).read (s.rip + BitVec.ofNat 64 j) =
      s.mem.read (s.rip + BitVec.ofNat 64 j) from patch_outside _ _ _ _ notPeer]

theorem Replay.commute {g : Grants} {owned : Option Socket} {table : DescriptorTable} {initial : Cpu}
    {s t : Cpu} {events : List Observation} {c : CloseCompletion} {a : Val} (byte : BitVec 8)
    (peer : Peer g initial a) (run : Replay c initial.rip (continuation initial) s events t)
    (allowed : ∀ e ∈ events, Granted g initial owned table e) :
    Replay c initial.rip (continuation initial) (patch s a byte) events (patch t a byte) := by
  induction run with
  | done => exact .done _
  | @ordinary s t u xs i ins live running pc guard bytes decoded retire tail ih =>
    have grant := allowed (userEvent s i) (by simp)
    have code : instruction i = .user ins := by
      rw [bytes, image_decode] at decoded
      exact Option.some.inj decoded
    have step := patch_step byte peer i ins code live grant
    rw [retire] at step
    have fetchSame : fetch (patch s a byte) (width i) = fetch s (width i) :=
      patch_fetch peer rfl (fun j fits => (grant.1 j fits).1)
    exact .ordinary i ins live running pc guard (fetchSame.trans bytes)
      (by rw [fetchSame]; exact decoded) step (ih (fun e member => allowed e (List.mem_cons_of_mem _ member)))
  | @close s u xs live running pc bytes decoded number tail ih =>
    have grant := allowed (closeEvent s) (by simp)
    have byteFetch : fetch (patch s a byte) 2 = fetch s 2 :=
      patch_fetch peer rfl (fun j fits => (grant.1 j fits).1)
    exact .close live running pc (byteFetch.trans bytes) (by rw [byteFetch]; exact decoded) number
      (ih (fun e member => allowed e (List.mem_cons_of_mem _ member)))

theorem concurrency_proof : requirements.concurrency := by
  intro g owned table c s mid t before after entry head tail stop
  have full : Finished c s t (before ++ after) := ⟨head.append tail, stop⟩
  have eventOrder := (complete entry full).2
  have allow (e : Observation) (mem : e ∈ before ++ after) : Granted g s owned table e :=
    all_granted entry e (eventOrder ▸ mem)
  exact ⟨fun a byte peer =>
    ⟨head.commute byte peer (fun e mem => allow e (List.mem_append_left _ mem)),
      tail.commute byte peer (fun e mem => allow e (List.mem_append_right _ mem))⟩,
    fun fd value => descriptor_prefix entry eventOrder c.reply fd value⟩

end Discv5.ShellClose.X86_64.Linux

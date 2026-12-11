import Proofs.Discv5ShellSendRISCV64LinuxGrants
import Proofs.Discv5ShellSendRISCV64LinuxAuthority
import Proofs.Discv5ShellSendRISCV64LinuxPatch
import Proofs.Discv5ShellNowLinuxRISCV64Trap

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc link userEnvCall user_trap)

set_option maxRecDepth 10000

theorem Replay.append {place : Placement} {completion : Completion} {base stop : Address}
    {s t u : Machine} {first second : List Observation} {pre post : List Effect}
    (a : Replay place completion base stop s first pre t)
    (b : Replay place completion base stop t second post u) :
    Replay place completion base stop s (first ++ second) (pre ++ post) u := by
  induction a with
  | done => exact b
  | ordinaryStep site member ordinary pc active fetch decode retire _ ih =>
    exact .ordinaryStep site member ordinary pc active fetch decode retire (ih b)
  | enterOS pc active fetch decode trap number flags _ ih =>
    exact .enterOS pc active fetch decode trap number flags (ih b)
  | inChild active step _ ih => exact .inChild active step (ih b)

theorem Mirrored.append {place : Placement} {completion : Completion} {initial : Machine} {action : Action}
    {s t u : Machine} {first second : List Observation} {pre post : List Effect}
    (a : Mirrored place completion initial action s first pre t)
    (b : Mirrored place completion initial action t second post u) :
    Mirrored place completion initial action s (first ++ second) (pre ++ post) u := by
  induction a with
  | done => exact b
  | next head patchHead _ ih =>
    simpa only [List.append_assoc] using Mirrored.next head patchHead (ih b)

structure RunState where
  machine : Machine
  registers : Registers
  trace : List Observation
  effects : List Effect

def begin (s : Machine) (registers : Registers) : RunState := ⟨s, registers, [], []⟩

def advance (place : Placement) (base : Address) (slot : Slot) (state : RunState) : RunState :=
  ⟨afterNative place base slot state.registers state.machine,
   nextRegisters place base slot state.registers state.machine,
   state.trace ++ [observe base (siteAt slot) state.machine], state.effects⟩

structure Reached (place : Placement) (completion : Completion) (initial : Machine) (action : Action)
    (state : RunState) (address : Address) : Prop where
  address : state.machine.regs.get? .PC = some address
  regs : agrees state.machine state.registers
  frame : Kept place initial initial state.machine
  replay : Replay place completion (pc initial) (link initial) initial
    state.trace state.effects state.machine
  authority : ∀ observation ∈ state.trace, Granted place initial action observation
  mirrored : Mirrored place completion initial action initial state.trace state.effects state.machine

theorem start {place : Placement} {completion : Completion} {initial : Machine} {action : Action}
    {rf : Registers} (known : agrees initial rf) (pcPresent : initial.regs.get? .PC = some (pc initial)) :
    Reached place completion initial action (begin initial rf) (pc initial) :=
  ⟨pcPresent, known, Kept.refl _ _ _, .done _, (fun _ h => by cases h), .done _⟩

theorem advanceReached {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} {completion : Completion} {state : RunState}
    (entry : Entry place table socket action initial) (slot : Slot)
    (before : Reached place completion initial action state (sitePC (pc initial) slot))
    (ordinary : slot ≠ 33) (scalar : ordinaryInstruction (operation slot).lower = true)
    (load : LoadGranted initial action ((operation slot).readAddress state.registers))
    (store : StoreGranted initial ((operation slot).writeAddress state.registers))
    (returns : slot = 49 → Sail.BitVec.access (state.registers .ra) 0 = 0#1) :
    Reached place completion initial action (advance place (pc initial) slot state)
      (nextPC (pc initial) slot state.registers) := by
  have step := nativeStep entry before.frame completion slot ordinary scalar state.registers before.regs
    before.address load store (targetEven (pc initial) entry.codeAlignment slot state.registers returns)
  refine ⟨step.address, step.known, before.frame.trans step.frame, ?_, ?_, ?_⟩
  · simpa only [advance, List.append_nil] using before.replay.append step.replay
  · intro observation member
    change observation ∈ state.trace ++ [_] at member
    rcases List.mem_append.mp member with old | new
    · exact before.authority observation old
    · cases List.mem_singleton.mp new
      exact nativeGranted entry slot ordinary before.regs load store
  · have stable (a : Address) (b : BitVec 8) (peer : Peer place initial action a) :=
      patchNative entry before.frame completion slot ordinary scalar state.registers before.regs before.address
        load store (targetEven (pc initial) entry.codeAlignment slot state.registers returns) peer (b := b)
    have mirrored := Mirrored.next step.replay stable (.done _)
    simpa only [advance, List.append_nil] using before.mirrored.append mirrored

structure Continued (place : Placement) (completion : Completion) (initial : Machine) (action : Action)
    (slot : Slot) (before after : RunState) (target : Address) : Prop where
  reached : Reached place completion initial action after target
  registers : after.registers = nextRegisters place (pc initial) slot before.registers before.machine
  memory : after.machine.mem = ((operation slot).memory place before.registers before.machine).mem
  trace : after.trace = before.trace ++ [observe (pc initial) (siteAt slot) before.machine]
  effects : after.effects = before.effects

private theorem afterNativeMemory (place : Placement) (base : Address) (slot : Slot)
    (rf : Registers) (s : Machine) :
    (afterNative place base slot rf s).mem = ((operation slot).memory place rf s).mem := by
  unfold afterNative Local.apply
  generalize dest : (operation slot).destination (currentView place (put s .nextPC (fallthroughPC base slot)))
    rf (fallthroughPC base slot) = selected
  have effect : ((operation slot).memory place rf (put s .nextPC (fallthroughPC base slot))).mem =
      ((operation slot).memory place rf s).mem := by
    unfold Local.memory
    cases (operation slot).valueStored rf with
    | none => rfl
    | some pair => cases pair; rfl
  rw [← effect]
  cases selected with
  | none => rfl
  | some pair =>
    obtain ⟨dst, value⟩ := pair
    exact dst.writeMemory _ _

theorem continueAt {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} {completion : Completion} {state : RunState}
    (entry : Entry place table socket action initial) (slot : Slot)
    (before : Reached place completion initial action state (sitePC (pc initial) slot))
    (ordinary : slot ≠ 33) (scalar : ordinaryInstruction (operation slot).lower = true)
    (load : LoadGranted initial action ((operation slot).readAddress state.registers))
    (store : StoreGranted initial ((operation slot).writeAddress state.registers))
    (returns : slot = 49 → Sail.BitVec.access (state.registers .ra) 0 = 0#1)
    {target : Address} (edge : nextPC (pc initial) slot state.registers = target) :
    ∃ result, Continued place completion initial action slot state result target := by
  let result := advance place (pc initial) slot state
  have next := advanceReached entry slot before ordinary scalar load store returns
  refine ⟨result, edge ▸ next, rfl, ?_, rfl, rfl⟩
  exact afterNativeMemory _ _ _ _ _

def afterSend (base : Address) (completion : Completion) (s : Machine) : Machine :=
  complete base completion (put s .nextPC (sendPC base + 4#64))

def sendState (place : Placement) (base : Address) (completion : Completion) (s : RunState) : RunState :=
  ⟨afterSend base completion s.machine, update s.registers .a0 (reply completion),
   s.trace ++ [.send (sendPC base) [(sendPC base, 4)] (arguments s.machine)],
   s.effects ++ [transferred place s.machine completion]⟩

private theorem sendReplay {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial s : Machine} {completion : Completion}
    (entry : Entry place table socket action initial)
    (stable : RuntimeStable place initial s)
    (loaded : ImageMapped (currentView place s) (pc initial) imageBytes)
    (atPC : s.regs.get? .PC = some (sendPC (pc initial)))
    (number : (arguments s).number = 206) (flags : (arguments s).flags = 0) :
    Replay place completion (pc initial) (link initial) s
      [.send (sendPC (pc initial)) [(sendPC (pc initial), 4)] (arguments s)]
      [transferred place s completion] (afterSend (pc initial) completion s) := by
  let base := pc initial
  have siteAtPC : s.regs.get? .PC = some (sitePC base 33) := atPC
  have fetched := fetchNativeLoaded entry stable loaded (slotListed 33) siteAtPC
  have trap : (prepare 4 (.ECALL ())).run s = .ok (userEnvCall (sendPC base))
      (put s .nextPC (sendPC base + 4#64)) := by
    have readPC : (get_arch_pc ()).run s = .ok (sendPC base) s := run_read _ _ _ atPC
    let ready := put s .nextPC (sendPC base + 4#64)
    have user : ready.regs.get? .cur_privilege = some .User :=
      (read_put_other _ _ _ _ (by decide)).trans (stable.1.trans entry.user)
    have readyPC : ready.regs.get? .PC = some (sendPC base) :=
      (read_put_other _ _ _ _ (by decide)).trans atPC
    have execute : (executeNative (.ECALL ())).run ready = .ok (userEnvCall (sendPC base)) ready :=
      user_trap ready (sendPC base) user readyPC
    simp only [prepare, run_bind, readPC, run_next_pc, execute, ready]
  have active : pc s ≠ link initial := by
    have now : pc s = sendPC base := by simp [pc, atPC, base]
    rw [now]
    have valid := entry.valid (code base) (by simp [immutable, base])
    have inside : (code base).Contains (sendPC base) :=
      offset_in_region valid (i := 88) (show 88 < 132 by decide)
    exact fun equal => entry.returnOutside (.inl (equal ▸ inside))
  exact .enterOS atPC active fetched.1 fetched.2 trap number flags (.done _)

private theorem patchArguments {s : Machine} {rf : Registers} (known : agrees s rf) (a : Address) (b : BitVec 8) :
    arguments (patch s a b) = arguments s := by
  have patched := patchKnown known a b
  change Call.mk (readGPR (patch s a b) (r GPR.a7.number)) (readGPR (patch s a b) (r GPR.a0.number))
    (readGPR (patch s a b) (r GPR.a1.number)) (readGPR (patch s a b) (r GPR.a2.number))
    (readGPR (patch s a b) (r GPR.a3.number)) (readGPR (patch s a b) (r GPR.a4.number))
    (readGPR (patch s a b) (r GPR.a5.number)) =
    Call.mk (readGPR s (r GPR.a7.number)) (readGPR s (r GPR.a0.number))
      (readGPR s (r GPR.a1.number)) (readGPR s (r GPR.a2.number))
      (readGPR s (r GPR.a3.number)) (readGPR s (r GPR.a4.number))
      (readGPR s (r GPR.a5.number))
  rw [readNative patched .a7, readNative patched .a0, readNative patched .a1, readNative patched .a2,
    readNative patched .a3, readNative patched .a4, readNative patched .a5,
    readNative known .a7, readNative known .a0, readNative known .a1, readNative known .a2,
    readNative known .a3, readNative known .a4, readNative known .a5]

private theorem patchBytes {place : Placement} {initial s : Machine} {action : Action} {a : Address}
    {b : BitVec 8} (peer : Peer place initial action a) {address : Address} {n : Nat}
    (loan : ∀ i < n, Readable initial action (address + BitVec.ofNat 64 i)) :
    readBytes place (patch s a b) address n = readBytes place s address n := by
  unfold readBytes
  apply List.map_congr_left
  intro i listed
  exact congrArg (fun byte => UInt8.ofBitVec (byte.getD 0)) (patchMemory (readPeerAway peer (loan i (List.mem_range.mp listed))))

theorem enterSend {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} {completion : Completion} {state : RunState}
    (entry : Entry place table socket action initial)
    (before : Reached place completion initial action state (sendPC (pc initial)))
    (number : state.registers .a7 = 206) (flags : state.registers .a3 = 0)
    (authority : SendAuthority place initial action (arguments state.machine)) :
    Reached place completion initial action (sendState place (pc initial) completion state)
      (pc initial + 92#64) := by
  let base := pc initial
  have x17 : (arguments state.machine).number = 206 := by
    change readGPR state.machine (r GPR.a7.number) = 206
    simp only [readGPR, GPR.runRead _ _ _ (before.regs .a7), number]
  have x13 : (arguments state.machine).flags = 0 := by
    change readGPR state.machine (r GPR.a3.number) = 0
    simp only [readGPR, GPR.runRead _ _ _ (before.regs .a3), flags]
  have stable := before.frame.runtime entry
  have playback := sendReplay (completion := completion) entry stable (imageStable entry before.frame.memory) before.address x17 x13
  have patchPlayback (a : Address) (b : BitVec 8) (peer : Peer place initial action a) :
      Replay place completion base (link initial) (patch state.machine a b)
        [.send (sendPC base) [(sendPC base, 4)] (arguments state.machine)]
        [transferred place state.machine completion] (patch (afterSend base completion state.machine) a b) := by
    have args := patchArguments before.regs a b
    have candidate := sendReplay (completion := completion) entry (patchRuntime stable peer.1)
      (patchLoaded entry before.frame.memory peer) before.address (args.symm ▸ x17) (args.symm ▸ x13)
    have same : transferred place (patch state.machine a b) completion = transferred place state.machine completion := by
      unfold transferred
      rw [args]
      dsimp only
      rw [patchBytes peer (fun i hi => ⟨_, by simp, authority.2.2.1 i hi⟩),
        patchBytes peer (fun i hi => ⟨_, by simp, authority.2.2.2.2.1 i hi⟩)]
    have completeEq : afterSend base completion (patch state.machine a b) =
        patch (afterSend base completion state.machine) a b := by
      unfold afterSend complete
      simp only [patchPut]
    rw [args, same, completeEq] at candidate
    exact candidate
  refine ⟨read_put _ _ _, ?_, ?_, before.replay.append playback, ?_, ?_⟩
  · exact agreesPC (agreesNext (agreesWrite (agreesNext before.regs _) .a0 _) _) _
  · exact (((before.frame.put .nextPC _ rfl).put .x10 _ rfl).put .nextPC _ rfl).put .PC _ rfl

  · intro observation member
    change observation ∈ state.trace ++ [_] at member
    rcases List.mem_append.mp member with old | new
    · exact before.authority observation old
    · cases List.mem_singleton.mp new
      refine ⟨?_, authority⟩
      have exactGranules : granulesAt (sitePC base 33) (siteAt 33).encoding = [(sendPC base, 4)] := by
        change granulesAt (sendPC base) (.base 0x00000073) = _
        have aligned : is_aligned_vaddr (.Virtaddr (sendPC base)) 4 = true := by
          rw [word_aligned_of_toNat]
          apply decide_eq_true
          have bound : base.toNat + 132 ≤ 2 ^ 64 :=
            entry.valid (code base) (by simp [immutable, base])
          have baseAlign : base.toNat % 4 = 0 := entry.codeAlignment
          unfold sendPC
          change base.toNat + 132 ≤ 18446744073709551616 at bound
          rw [BitVec.toNat_add]
          change ((base.toNat + 88) % 2 ^ 64) % 4 = 0
          rw [Nat.mod_eq_of_lt (show base.toNat + 88 < 18446744073709551616 by omega)]
          omega
        simp [granulesAt, aligned]
      rw [← exactGranules]
      exact parentFetchAuthority entry (slotListed 33)
  · exact before.mirrored.append (.next playback patchPlayback (.done _))

end Discv5.ShellSend.RISCV64.Linux

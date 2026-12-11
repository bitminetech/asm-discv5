import Proofs.Discv5ShellSendRISCV64LinuxExecute
import Proofs.Discv5ShellSockaddrRISCV64LinuxMemory

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (pc link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)
open Discv5.ShellSockaddr.RISCV64.Linux (writeRAM_outside)

def localRegisters : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x9
  | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x17
  | .x18 | .x19 | .x20 | .x21 | .x22 | .x28 | .x31 => true
  | _ => false

structure Kept (place : Placement) (entry source to : Machine) : Prop where
  registers : ∀ r, localRegisters r = false → to.regs.get? r = source.regs.get? r
  memory : ∀ p, ¬WritableByte place entry p → to.mem[p.toNat]? = source.mem[p.toNat]?
  tags : to.tags = source.tags
  output : to.sailOutput = source.sailOutput
  counter : to.cycleCount = source.cycleCount
  choice : to.choiceState = source.choiceState

theorem Kept.refl (place : Placement) (entry live : Machine) : Kept place entry live live :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {place : Placement} {entry p q v : Machine}
    (left : Kept place entry p q) (right : Kept place entry q v) : Kept place entry p v :=
  ⟨fun r h => (right.registers r h).trans (left.registers r h),
    fun a h => (right.memory a h).trans (left.memory a h), right.tags.trans left.tags,
    right.output.trans left.output, right.counter.trans left.counter, right.choice.trans left.choice⟩

theorem Kept.put {place : Placement} {entry p q : Machine} (kept : Kept place entry p q)
    (register : Register) (value : RegisterType register) (localReg : localRegisters register = true) :
    Kept place entry p (put q register value) := by
  refine ⟨fun r hr => ?_, kept.memory, kept.tags, kept.output, kept.counter, kept.choice⟩
  rw [read_put_other]
  · exact kept.registers r hr
  · intro same
    subst r
    exact Bool.noConfusion (localReg.symm.trans hr)

theorem Kept.writeGPR {place : Placement} {entry p q : Machine} (kept : Kept place entry p q)
    (register : GPR) (value : Address) : Kept place entry p (register.write q value) := by
  cases register
  · exact kept
  all_goals
    simp only [GPR.write]
    apply kept.put
    rfl

theorem Kept.runtime {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {entry live : Machine} (boundary : Entry place table socket action entry)
    (kept : Kept place entry entry live) : RuntimeStable place entry live := by
  refine ⟨kept.registers .cur_privilege rfl, kept.tags, ?_⟩
  intro a metadata
  apply kept.memory
  rintro ⟨region, member, v, inside, backing⟩
  exact metadata (backing ▸ boundary.ordinaryBacking v (.inl ⟨region, member, inside⟩))

theorem Local.keeps {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {entry s : Machine} (boundary : Entry place table socket action entry)
    (op : Local) (rf : Registers) (cur next : Address)
    (loan : StoreGranted entry (op.writeAddress rf)) :
    Kept place entry s (op.apply place rf cur next s) := by
  have mem : Kept place entry s (op.memory place rf s) := by
    cases op
    all_goals try exact Kept.refl _ _ _
    case store64 src dst offset =>
      let addr := rf dst + offset.signExtend 64
      obtain ⟨aligned, spans⟩ := loan addr rfl
      have cont := boundary.granuleContiguous addr 8 (.inr (.inr rfl)) aligned
        (fun i hi => .inr (.inr (spans i hi)))
      refine ⟨fun _ _ => rfl, ?_, rfl, rfl, rfl, rfl⟩
      intro a forbidden
      apply writeRAM_outside
      intro i hi same
      obtain ⟨r, hr, inside⟩ := spans i hi
      exact forbidden ⟨r, hr, _, inside, (cont i hi).trans same.symm⟩
  have step := mem.put .nextPC (op.target rf cur next) rfl
  unfold Local.apply
  cases op.destination (currentView place s) rf next with
  | none => exact step
  | some result =>
    cases result
    exact step.writeGPR _ _

def fallthroughPC (base : Address) (slot : Slot) : Address :=
  sitePC base slot + BitVec.ofNat 64 (siteAt slot).encoding.width

def nextRegisters (place : Placement) (base : Address) (slot : Slot) (rf : Registers)
    (s : Machine) : Registers :=
  (((operation slot).destination (currentView place s) rf (fallthroughPC base slot)).map
    fun (dst, value) => update rf dst value).getD rf

def nextPC (base : Address) (slot : Slot) (rf : Registers) : Address :=
  (operation slot).target rf (sitePC base slot) (fallthroughPC base slot)

def afterNative (place : Placement) (base : Address) (slot : Slot) (rf : Registers)
    (s : Machine) : Machine :=
  put ((operation slot).apply place rf (sitePC base slot) (fallthroughPC base slot)
    (put s .nextPC (fallthroughPC base slot))) .PC (nextPC base slot rf)

structure NativeStepFacts (place : Placement) (completion : Completion) (initial s : Machine)
    (slot : Slot) (rf : Registers) : Prop where
  replay : Replay place completion (pc initial) (link initial) s
    [observe (pc initial) (siteAt slot) s] [] (afterNative place (pc initial) slot rf s)
  address : (afterNative place (pc initial) slot rf s).regs.get? .PC = some (nextPC (pc initial) slot rf)
  known : agrees (afterNative place (pc initial) slot rf s) (nextRegisters place (pc initial) slot rf s)
  frame : Kept place initial s (afterNative place (pc initial) slot rf s)

theorem nativeStepLoaded {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial s : Machine} (entry : Entry place table socket action initial)
    (stable : RuntimeStable place initial s)
    (loaded : ImageMapped (currentView place s) (pc initial) imageBytes) (completion : Completion)
    (slot : Slot) (ordinary : slot ≠ 33) (scalar : ordinaryInstruction (operation slot).lower = true)
    (rf : Registers) (known : agrees s rf)
    (atPC : s.regs.get? .PC = some (sitePC (pc initial) slot))
    (load : LoadGranted initial action ((operation slot).readAddress rf))
    (store : StoreGranted initial ((operation slot).writeAddress rf))
    (aligned : Sail.BitVec.access (nextPC (pc initial) slot rf) 0 = 0#1) :
    NativeStepFacts place completion initial s slot rf := by
  let cur := sitePC (pc initial) slot
  let next := fallthroughPC (pc initial) slot
  let ready := put s .nextPC next
  have listed := slotListed slot
  have readyStable : RuntimeStable place initial ready :=
    ⟨(read_put_other _ _ _ _ (by decide)).trans stable.1, stable.2.1, stable.2.2⟩
  have prepared := agreesNext known next
  have readyPC : ready.regs.get? .PC = some cur :=
    (read_put_other s .nextPC .PC next (by decide)).trans atPC
  have readyNext : ready.regs.get? .nextPC = some next := read_put s .nextPC next
  have decoded := fetchNativeLoaded entry stable loaded listed atPC
  have effect := executeLocal entry readyStable prepared (operation slot) scalar
    cur next readyPC readyNext load store aligned
  rw [operationPinned] at effect
  have nextEffect := Local.nextPC (operation slot) place rf cur next ready
  have retired := retireSite listed cur (nextPC (pc initial) slot rf) atPC effect nextEffect
  have valid := entry.valid (code (pc initial)) (by simp [immutable])
  have inside : (code (pc initial)).Contains cur :=
    offset_in_region valid (by
      change (siteAt slot).offset < 132
      have width := (siteGeometry listed).2.1
      omega)
  have active : pc s ≠ link initial := by
    have atCurrent : pc s = cur := by simp [pc, atPC, cur]
    rw [atCurrent]
    exact fun equal => entry.returnOutside (.inl (equal ▸ inside))
  have stepFrame := (Kept.refl place initial s).put .nextPC next rfl
  exact ⟨.ordinaryStep _ listed (nativeOffset ordinary) atPC active decoded.1 decoded.2 retired (.done _),
    read_put _ _ _, agreesPC (Local.applyAgrees (op := operation slot) (place := place)
      (current := cur) (next := next) prepared) (nextPC (pc initial) slot rf),
    (stepFrame.trans (Local.keeps entry (operation slot) rf cur next store)).put .PC _ rfl⟩

theorem nativeStep {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial s : Machine} (entry : Entry place table socket action initial)
    (kept : Kept place initial initial s) (completion : Completion)
    (slot : Slot) (ordinary : slot ≠ 33) (scalar : ordinaryInstruction (operation slot).lower = true)
    (rf : Registers) (known : agrees s rf)
    (atPC : s.regs.get? .PC = some (sitePC (pc initial) slot))
    (load : LoadGranted initial action ((operation slot).readAddress rf))
    (store : StoreGranted initial ((operation slot).writeAddress rf))
    (aligned : Sail.BitVec.access (nextPC (pc initial) slot rf) 0 = 0#1) :
    NativeStepFacts place completion initial s slot rf :=
  nativeStepLoaded entry (kept.runtime entry) (imageStable entry kept.memory) completion
    slot ordinary scalar rf known atPC load store aligned

end Discv5.ShellSend.RISCV64.Linux

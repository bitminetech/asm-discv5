import Proofs.Discv5ShellOpenRISCV64LinuxExecute
import Proofs.Discv5ShellOpenRISCV64LinuxFetch
import Proofs.Discv5ShellSockaddrRISCV64LinuxMemory

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (pc link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)
open Discv5.ShellSockaddr.RISCV64.Linux (writeRAM_outside)

def localRegisters : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x9
  | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x17
  | .x18 | .x19 | .x20 | .x21 | .x22 | .x28 | .x29 | .x31 => true
  | _ => false

structure Kept (place : Placement) (entry source to : Machine) : Prop where
  registers : ∀ r, localRegisters r = false → to.regs.get? r = source.regs.get? r
  memory : ∀ p, ¬WritableBacking place entry p → to.mem[p.toNat]? = source.mem[p.toNat]?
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

theorem Kept.runtime {place : Placement} {ep : UDPEndpoint} {entry live : Machine} (boundary : Entry place ep entry)
    (kept : Kept place entry entry live) : RuntimeStable place entry live := by
  refine ⟨kept.registers .cur_privilege rfl, kept.tags, ?_⟩
  intro a metadata
  apply kept.memory
  rintro ⟨v, ⟨region, member, inside⟩, backing⟩
  exact metadata (backing ▸ boundary.ordinaryBacking v ⟨region, by simp [member], inside⟩)

theorem Local.keeps {place : Placement} {ep : UDPEndpoint} {entry s : Machine} (boundary : Entry place ep entry)
    (op : Local) (rf : Registers) (cur next : Address)
    (loan : StoreGranted entry (op.writeAddress rf)) :
    Kept place entry s (op.apply place rf cur next s) := by
  have mem : Kept place entry s (op.memory place rf s) := by
    cases op
    all_goals try exact Kept.refl _ _ _
    case store src dst offset size =>
      let addr := rf dst + offset.signExtend 64
      obtain ⟨aligned, spans⟩ := loan addr size.bytes rfl
      have width : size.bytes = 1 ∨ size.bytes = 2 ∨ size.bytes = 4 ∨ size.bytes = 8 := by
        cases size <;> simp [StoreWidth.bytes]
      have cont := boundary.contiguous addr size.bytes width (.inr (.inr
        ⟨aligned, fun i hi => by
          obtain ⟨r, hr, inside⟩ := spans i hi
          exact ⟨r, by simp [hr], inside⟩⟩))
      refine ⟨fun _ _ => rfl, ?_, rfl, rfl, rfl, rfl⟩
      intro a forbidden
      apply writeRAM_outside
      intro i hi same
      exact forbidden ⟨addr + BitVec.ofNat 64 i, spans i hi, (cont i hi).trans same.symm⟩
  have step := mem.put .nextPC (op.target rf cur next) rfl
  unfold Local.apply
  cases op.destination (memoryView place s) rf next with
  | none => exact step
  | some result =>
    cases result
    exact step.writeGPR _ _

def fallthroughPC (base : Address) (slot : Slot) : Address :=
  sitePC base slot + BitVec.ofNat 64 (siteAt slot).encoding.width

def nextRegisters (place : Placement) (base : Address) (slot : Slot) (rf : Registers)
    (s : Machine) : Registers :=
  (((operation slot).destination (memoryView place s) rf (fallthroughPC base slot)).map
    fun (dst, value) => update rf dst value).getD rf

def nextPC (base : Address) (slot : Slot) (rf : Registers) : Address :=
  (operation slot).target rf (sitePC base slot) (fallthroughPC base slot)

def afterNative (place : Placement) (base : Address) (slot : Slot) (rf : Registers)
    (s : Machine) : Machine :=
  put ((operation slot).apply place rf (sitePC base slot) (fallthroughPC base slot)
    (put s .nextPC (fallthroughPC base slot))) .PC (nextPC base slot rf)

theorem readGPR_known {s : Machine} {rf : Registers} (known : agrees s rf) (g : GPR) :
    readGPR s (r g.number) = rf g := by
  simp [readGPR, g.runRead s _ (known g)]

theorem Local.granted {place : Placement} {ep : UDPEndpoint} {initial s : Machine} (entry : Entry place ep initial)
    {rf : Registers} (known : agrees s rf) (op : Local)
    (load : LoadGranted initial (op.readAddress rf))
    (store : StoreGranted initial (op.writeAddress rf)) :
    ((accesses op.lower s).1.elim True (fun (a, n) => readLoan place initial a n)) ∧
      ((accesses op.lower s).2.elim True (fun (a, n) => writeLoan place initial a n)) := by
  have readGranted {a n} (inside : ∀ i < n,
      inRegions (readableRegions initial) (a + BitVec.ofNat 64 i)) : readLoan place initial a n := by
    intro i hi
    have loan := inside i hi
    have split := loan
    obtain ⟨region, member, bounded⟩ := split
    exact ⟨loan, entry.read _ loan, entry.ordinaryBacking _ ⟨region, by simp [member], bounded⟩⟩
  have writeGranted {a n} (inside : ∀ i < n,
      inRegions (writableRegions initial) (a + BitVec.ofNat 64 i)) : writeLoan place initial a n := by
    intro i hi
    have loan := inside i hi
    have split := loan
    obtain ⟨region, member, bounded⟩ := split
    exact ⟨loan, entry.write _ loan, entry.ordinaryBacking _ ⟨region, by simp [member], bounded⟩⟩
  cases op
  all_goals try exact ⟨True.intro, True.intro⟩
  case load64 dst src imm =>
    simp only [Local.lower, accesses, readGPR_known known, Option.elim]
    exact ⟨readGranted (load _ rfl).2, True.intro⟩
  case store src dst imm width =>
    simp only [Local.lower, accesses, readGPR_known known, Option.elim]
    exact ⟨True.intro, writeGranted (store _ _ rfl).2⟩

def localObservation (slot : Slot) (s : Machine) : Observation :=
  let i := siteAt slot
  .user (pc s) (Discv5.LoadBE.RISCV64.granulesAt (pc s) i.encoding)
    (accesses i.scalar s).1 (accesses i.scalar s).2 (operands i.scalar s)

structure NativeStepFacts (place : Placement) (initial s : Machine)
    (slot : Slot) (rf : Registers) : Prop where
  fetched : currentAt initial s (siteAt slot)
  granted : userLoan place initial s (siteAt slot)
  retired : (retire (siteAt slot).encoding.width (siteAt slot).instr).run s =
    .ok true (afterNative place (pc initial) slot rf s)
  replay : ∀ c, Replay place c initial s [localObservation slot s] [] (afterNative place (pc initial) slot rf s)
  address : (afterNative place (pc initial) slot rf s).regs.get? .PC = some (nextPC (pc initial) slot rf)
  known : agrees (afterNative place (pc initial) slot rf s) (nextRegisters place (pc initial) slot rf s)
  frame : Kept place initial s (afterNative place (pc initial) slot rf s)

theorem nativeStep {place : Placement} {ep : UDPEndpoint} {initial s : Machine} (entry : Entry place ep initial)
    (kept : Kept place initial initial s) (slot : Slot)
    (ordinary : (siteAt slot).instr ≠ .ECALL ()) (scalar : ordinaryInstruction (operation slot).lower = true)
    (rf : Registers) (known : agrees s rf)
    (atPC : s.regs.get? .PC = some (sitePC (pc initial) slot))
    (load : LoadGranted initial ((operation slot).readAddress rf))
    (store : StoreGranted initial ((operation slot).writeAddress rf))
    (arith : ArithmeticReady (operation slot) rf)
    (aligned : Sail.BitVec.access (nextPC (pc initial) slot rf) 0 = 0#1) :
    NativeStepFacts place initial s slot rf := by
  let cur := sitePC (pc initial) slot
  let next := fallthroughPC (pc initial) slot
  let ready := put s .nextPC next
  have listed := slotListed slot
  have stable := kept.runtime entry
  have readyStable : RuntimeStable place initial ready :=
    ⟨(read_put_other _ _ _ _ (by decide)).trans stable.1, stable.2.1, stable.2.2⟩
  have prepared := agreesNext known next
  have readyPC : ready.regs.get? .PC = some cur :=
    (read_put_other s .nextPC .PC next (by decide)).trans atPC
  have readyNext : ready.regs.get? .nextPC = some next := read_put s .nextPC next
  have hFrame : Frame place initial s := ⟨stable, kept.memory⟩
  have decoded := currentAt_of_entry entry hFrame listed atPC
  have effect := executeLocal entry readyStable prepared (operation slot) scalar
    cur next readyPC readyNext load store arith aligned
  rw [operationPinned] at effect
  have nextEffect := Local.nextPC (operation slot) place rf cur next ready
  have retired := retireSite listed cur (nextPC (pc initial) slot rf) atPC effect nextEffect
  have stepFrame := (Kept.refl place initial s).put .nextPC next rfl
  have permissions := Local.granted entry known (operation slot) load store
  rw [operationPinned] at permissions
  exact ⟨decoded, permissions, retired, fun _ => .ordinary _ decoded ordinary permissions retired (.done _),
    read_put _ _ _, agreesPC (Local.applyAgrees (op := operation slot) (place := place)
      (current := cur) (next := next) prepared) (nextPC (pc initial) slot rf),
    (stepFrame.trans (Local.keeps entry (operation slot) rf cur next store)).put .PC _ rfl⟩

end Discv5.ShellOpen.RISCV64.Linux

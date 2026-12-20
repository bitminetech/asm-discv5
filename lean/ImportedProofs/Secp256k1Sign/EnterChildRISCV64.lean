import ImportedProofs.Secp256k1Sign.ArgumentGrantsRISCV64

namespace Discv5.IDSign.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite PeerPlatform PeerLocalPath
  SamePermission WrapperFetchPermission NativeEffects applyPeer)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

theorem Edge.prepared_pc (edge : Edge) (linked : LinkLayout) (base : Addr) (s : CPU)
    (start : s.pc = base + BitVec.ofNat 64 edge.setupOffset) :
    (edge.prepare s).pc = base + BitVec.ofNat 64 (edge.site linked).offset := by
  have pc := linear_block_pc (s := s) (arguments_linear edge linked)
  rw [fold_projected_ops (edge.argument_ops linked)] at pc
  change (edge.prepare s).pc = _ at pc
  rw [pc, start, BitVec.add_assoc, ← BitVec.ofNat_add]
  have offsets : edge.setupOffset + blockLength (edge.arguments linked) = (edge.site linked).offset := by
    cases edge <;> cases linked <;> decide +kernel
  rw [offsets]

theorem Edge.enter_child {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial s : CPU}
    (edge : Edge) (linked : LinkLayout) (base : Addr)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (permissions : SamePermission initial s) (ram : RAMFrame ordinary entered m)
    (start : s.pc = base + BitVec.ofNat 64 edge.setupOffset)
    (loaded : ∀ site ∈ edge.site linked :: edge.arguments linked,
      let pc := base + BitVec.ofNat 64 site.offset
      pc.toNat % 2 = 0 ∧ WrapperFetchPermission { s with pc := pc } ∧
        instructionBits s.mem pc = site.encoding.fetchResult)
    (aligned : Sail.BitVec.access (base + edge.targetOffset linked) 0 = 0#1)
    (argumentPeers : List (Option (PeerWrite layout ordinary)))
    (ticks : argumentPeers.length = (edge.arguments linked).length)
    (callPeer : Option (PeerWrite layout ordinary)) :
    ∃ ready child,
      ScheduledLocal layout ordinary linked base m argumentPeers (edge.arguments linked)
        (wrapperObservations s (edge.arguments linked)) ready ∧
      PeerLocalPath layout ordinary ready [callPeer] [(edge.site linked).instr] child ∧
      VirtualState layout child (edge.entryState linked base (edge.prepare s)) ∧
      SystemRegistersAgree m child ∧ RAMFrame ordinary m child ∧
      NativeEffects (applyPeer ready callPeer) child ∧
      (∀ a ∈ edge.fetches linked base, a.Within layout.observed) := by
  have argumentLoaded : ∀ site ∈ edge.arguments linked,
      let pc := base + BitVec.ofNat 64 site.offset
      pc.toNat % 2 = 0 ∧ WrapperFetchPermission { s with pc := pc } ∧
        instructionBits s.mem pc = site.encoding.fetchResult :=
    fun site member => loaded site (List.mem_cons_of_mem _ member)
  have grants := argument_fetch_of_loaded edge linked base s start argumentLoaded
  obtain ⟨ready, arguments, readyView, readySystem, readyRAM⟩ :=
    (argument_path edge linked base s start grants).scheduled platform view system permissions ram argumentPeers ticks
  have readyPC := edge.prepared_pc linked base s start
  have memory := (edge.arguments_effect s).2.2
  have readyPermission : SamePermission initial (edge.prepare s) := by
    intro a
    rw [memory]
    exact permissions a
  obtain ⟨even, executable, bits⟩ := loaded (edge.site linked) (List.mem_cons_self)
  have readyExecutable : WrapperFetchPermission (edge.prepare s) := by
    constructor
    · simpa only [readyPC, memory] using executable.word
    · simpa only [readyPC, memory] using executable.low
    · simpa only [readyPC, memory] using executable.high
  have readyBits : instructionBits (edge.prepare s).mem (edge.prepare s).pc = (edge.site linked).encoding.fetchResult := by
    simpa only [readyPC, memory] using bits
  have readyEven : (edge.prepare s).pc.toNat % 2 = 0 := by
    simpa only [readyPC] using even
  obtain ⟨child, call, childView, childSystem, childRAM, effects, seen⟩ :=
    edge.scheduled linked base platform readyPC readyBits readyView (system.trans readySystem)
      readyPermission (ram.trans readyRAM) readyExecutable readyEven aligned callPeer
  exact ⟨ready, child, arguments, call, childView, readySystem.trans childSystem,
    readyRAM.trans childRAM, effects, seen⟩

end Discv5.IDSign.RISCV64

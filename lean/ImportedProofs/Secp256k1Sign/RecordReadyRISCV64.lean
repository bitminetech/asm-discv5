import ImportedProofs.Secp256k1Sign.RecordGrantRISCV64
import ImportedProofs.Secp256k1Sign.RecordTraceRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects SamePermission PeerPlatform
  PeerWrite PeerLocalPath applyPeer applyPeer_effects)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPBytes.RISCV64 (LinuxBoundary textRegion CodeLoaded)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 2200000

/-- The wrapper and its byte encoder share one RAM mapping. The platform
    supplies byte permissions and translation, independent of the table values. -/
structure LoopPlatform (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (state work : Addr) (initial : CPU) (entered : RegisterMachine) : Prop
    extends LoopGrant layout p l state work where
  wrapper : PeerPlatform layout p.ordinary entered initial
  observedCode : ∀ q, (textRegion (bytePC l)).Contains q → layout.observed q
  dataOnly : ∀ q, (⟨work,2112⟩ : Region).Contains q → (initial.mem.perm q).x = false
  word : ∀ s, SamePermission initial s → (Access.read (state + 496) .double).permitted s.mem = true
  metadata : ∀ s, SamePermission initial s → ∀ q, (⟨state,2096⟩ : Region).Contains q →
    (Access.read q .byte).permitted s.mem = true
  native : ∀ m, SystemRegistersAgree entered m → RAMFrame p.ordinary entered m →
    LinuxBoundary p m (textRegion (bytePC l)) ⟨state,2096⟩ ⟨work,2112⟩

/-- Additional text executed after encoding the entry table. -/
def extraText (l : LinkLayout) (q : Addr) : Prop :=
  (⟨linkedAddress l + relative l .contentHeader,68⟩ : Region).Contains q ∨
  (⟨linkedAddress l + relative l .contentCopy,20⟩ : Region).Contains q

structure Ready (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (initial : CPU) (entered : RegisterMachine) (s : CPU) (m : RegisterMachine) : Prop where
  view : VirtualState layout m s
  caller : CallerCode l s
  bytes : CodeLoaded p (bytePC l) m
  sys : SystemRegistersAgree entered m
  ram : RAMFrame p.ordinary entered m
  perms : SamePermission initial s
  extra : ∀ q, extraText l q → (initial.mem.perm q).x = true → s.mem.read8 q = initial.mem.read8 q

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
  {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {sk : Vector UInt8 32}
  {i : Nat} {e : EntrySet.Entry} {part : Part}

theorem Ready.retained (start : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered)
    (map : VirtualState layout u t) (sys : SystemRegistersAgree m u) (ram : RAMFrame p.ordinary m u)
    (perms : SamePermission s t)
    (callerKept : ∀ q, (s.mem.perm q).x = true → t.mem.read8 q = s.mem.read8 q)
    (childKept : ∀ q, (textRegion (bytePC l)).Contains q → t.mem.read8 q = s.mem.read8 q) :
    Ready layout p l initial entered t u := by
  have code := start.caller.retained perms callerKept
  refine ⟨map,code,?_,start.sys.trans sys,start.ram.trans ram,
    fun q => (start.perms q).trans (perms q),
    fun q code exec => (callerKept q (by rw [← start.perms q];exact exec)).trans (start.extra q code exec)⟩
  intro j fit
  have bound : j < 112 := by
    have size : RLPBytes.Image.riscv64Bytes.length ≤ 112 := by decide +kernel
    omega
  have inside : (textRegion (bytePC l)).Contains (bytePC l + BitVec.ofNat 64 j) :=
    offset_in (field_geometry l .key).1 bound
  have seen := os.observedCode _ inside
  have first := start.bytes j fit
  change (m.mem[(p.physical (bytePC l + BitVec.ofNat 64 j)).toNat]?).getD 0 = _ at first
  change (u.mem[(p.physical (bytePC l + BitVec.ofNat 64 j)).toNat]?).getD 0 = _
  rw [os.mapping,start.view.ram _ seen] at first
  rw [os.mapping,map.ram _ seen,childKept _ inside,first]

theorem Ready.move (start : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered)
    (map : VirtualState layout u t) (sys : SystemRegistersAgree m u) (ram : RAMFrame p.ordinary m u)
    (same : t.mem = s.mem) : Ready layout p l initial entered t u := by
  exact start.retained os map sys ram (by intro q;rw [same])
    (by intro q _;rw [same]) (by intro q _;rw [same])

theorem Ready.linear {code : List Site}
    (start : Ready layout p l initial entered s m) (os : LoopPlatform layout p l state work initial entered)
    (steps : LogicalLocalPath l (linkedAddress l) s code t)
    (same : t.mem = s.mem)
    (peers : List (Option (PeerWrite layout p.ordinary))) (ticks : peers.length = code.length) :
    ∃ u, ScheduledLocal layout p.ordinary l (linkedAddress l) m peers code (wrapperObservations s code) u ∧
      Ready layout p l initial entered t u ∧ NativeEffects m u := by
  obtain ⟨u,run,view,sys,ram⟩ := steps.scheduled os.wrapper start.view start.sys start.perms start.ram peers ticks
  exact ⟨u,run,start.move os view sys ram same,run.nativeEffects⟩

structure Setup (layout : TranslatedMemory) (p : Placement) (l : LinkLayout) (part : Part)
    (s : CPU) (m : RegisterMachine) (peers : List (Option (PeerWrite layout p.ordinary)))
    (peer : Option (PeerWrite layout p.ordinary)) (mid u : RegisterMachine) : Prop where
  steps : ScheduledLocal layout p.ordinary l (linkedAddress l) m peers (argsBlock l part)
    (wrapperObservations s (argsBlock l part)) mid
  call : PeerLocalPath layout p.ordinary mid [peer] [(callSite l part.edge).instr] u
  safeFetch : ∀ a ∈ fetches part.edge l (linkedAddress l), a.Within layout.observed
  effects : NativeEffects m u

theorem Ready.setup (start : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered)
    (pc : s.pc = linkedAddress l + BitVec.ofNat 64 (argsOffset part))
    (it : Iteration x i e) (ptr : s.reg 20 = location state i)
    (peers : List (Option (PeerWrite layout p.ordinary))) (ticks : peers.length = (argsBlock l part).length)
    (peer : Option (PeerWrite layout p.ordinary)) :
    ∃ mid u, Setup layout p l part s m peers peer mid u ∧
      Ready layout p l initial entered (fieldCall l part s) u := by
  have fit := (it.part part).2.2.2
  have addr : (⟨state,2096⟩ : Region).Contains (part.sizeAddress (s.reg 20)) := by
    rw [ptr,Part.sizeAddress,location,BitVec.add_assoc,← BitVec.ofNat_add]
    exact offset_in os.stateValid (by omega)
  obtain ⟨steps,atCall⟩ := prepare_field part start.caller pc (os.metadata _ start.perms _ addr)
  obtain ⟨mid,ran,ready,effects⟩ := start.linear os steps rfl peers ticks
  obtain ⟨out,call,mapped,system,ram,kept,fetch⟩ :=
    ready.caller.call part.edge os.wrapper atCall ready.view ready.sys ready.perms ready.ram peer
  exact ⟨mid,out,⟨ran,call,fetch,effects.trans ((applyPeer_effects _ _).trans kept)⟩,
    ready.move os mapped system ram rfl⟩

theorem Ready.write (start : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered)
    (map : VirtualState layout u t) (sys : SystemRegistersAgree m u) (ram : RAMFrame p.ordinary m u)
    {off : Nat} {bs : Bytes} (fit : off + bs.length ≤ 2112)
    (same : t.mem = s.mem.writeBytes (work + BitVec.ofNat 64 off) bs) :
    Ready layout p l initial entered t u := by
  have outside (q : Addr) (away : ¬(⟨work,2112⟩ : Region).Contains q) : t.mem.read8 q = s.mem.read8 q := by
    rw [same]
    apply Crypto.ARM64.Imported.read8_of_cell
    apply Copy.ARM64.writeBytes_outside
    rintro ⟨j,hj,eq⟩
    apply away
    rw [eq,BitVec.add_assoc,← BitVec.ofNat_add]
    exact offset_in os.workValid (by omega)
  apply start.retained os map sys ram
  · intro q
    rw [same,Copy.ARM64.writeBytes_perm]
  · intro q exec
    apply outside
    intro atWork
    rw [← start.perms,os.dataOnly q atWork] at exec
    contradiction
  · intro q atCode
    apply outside
    intro atWork
    exact (os.native _ start.sys start.ram).disjoint q q atCode atWork rfl

end Discv5.RecordBuild.RISCV64

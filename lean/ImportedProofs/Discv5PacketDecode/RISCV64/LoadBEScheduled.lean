import ImportedProofs.Discv5PacketDecode.RISCV64.LoadBEFetch
import ImportedProofs.Discv5PacketDecode.RISCV64.LoadBETrace

namespace Discv5.PacketDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LoadBE.RISCV64 (Site Encoding textRegion LoadedImage)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority
  readView PeerPlatform PeerWrite PeerLocalPath SamePermission applyPeer applyPeer_sys
  applyPeer_frame applyPeer_view frame_widen)

set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

private def isStore : Op → Bool
  | .store .. => true
  | _ => false

private theorem nonstore_memory (op : Op) (width : Nat) (s : CPU) (known : isStore op = false) :
    ((⟨op,width⟩ : Instruction).step s).mem = s.mem := by
  cases op
  case branch =>
    simp only [Instruction.step]
    split <;> rfl
  case store => cases known
  all_goals rfl

theorem load_be_step_memory (i : Fin 10) (s : CPU) : ((loadBEInstruction i).step s).mem = s.mem :=
  nonstore_memory _ _ s ((show ∀ i : Fin 10, isStore (loadBEOp i) = false by decide +kernel) i)

/-- Every observation is taken at the actual translated instruction boundary, after
the selected peer write and before the native retirement. -/
inductive LoadBEObservedPath (layout : TranslatedMemory) (ordinary : Addr → Prop) (base : Addr) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) → List (Fin 10) →
      List Discv5.LoadBE.RISCV64.Access → RegisterMachine → Prop
  | nil (s : RegisterMachine) : LoadBEObservedPath layout ordinary base s [] [] [] s
  | cons {before next last : RegisterMachine} {peer : Option (PeerWrite layout ordinary)}
      {peers : List (Option (PeerWrite layout ordinary))} {i : Fin 10} {rest : List (Fin 10)}
      {trace : List Discv5.LoadBE.RISCV64.Access} {logical : CPU}
      (view : VirtualState layout (applyPeer before peer) logical)
      (pc : logical.pc = base + BitVec.ofNat 64 (loadBESitePlan i).offset)
      (ran : stepScalar.run (applyPeer before peer) = .ok (some (loadBESitePlan i).instr) next)
      (frame : RAMFrame layout.owned (applyPeer before peer) next)
      (effects : Discv5.Reseed.RISCV64.NativeEffects (applyPeer before peer) next)
      (tail : LoadBEObservedPath layout ordinary base next peers rest trace last) :
      LoadBEObservedPath layout ordinary base before (peer :: peers) (i :: rest)
        (Discv5.LoadBE.RISCV64.observe
          (base + BitVec.ofNat 64 (loadBESitePlan i).offset) (loadBESitePlan i)
          (logical.reg 10#5) :: trace) last

theorem LoadBEObservedPath.native {layout ordinary base m peers plan trace final}
    (path : LoadBEObservedPath layout ordinary base m peers plan trace final) :
    PeerLocalPath layout ordinary m peers (plan.map fun i => (loadBESitePlan i).instr) final := by
  induction path with
  | nil s => exact .nil s
  | cons _ _ ran frame _ _ ih => exact .cons ran frame ih

theorem load_be_scheduled {base : Addr} {s initial : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m start : RegisterMachine}
    {plan : List (Fin 10)}
    (ordered : LeafLocalPath base s plan)
    (align : base.toNat % 4 = 0) (fit : (textRegion base).Valid)
    (loaded : LoadedImage (readView s.mem layout.observed layout.observed) base)
    (grant : ∀ offset width, offset + width ≤ Discv5.LoadBE.Image.riscv64Bytes.length →
      s.mem.canExec (base + BitVec.ofNat 64 offset) width = true)
    (platform : PeerPlatform layout ordinary start initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree start m)
    (permissions : SamePermission initial s) (metadata : RAMFrame ordinary start m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = plan.length) :
    ∃ final, LoadBEObservedPath layout ordinary base m peers plan (loadBETrace base s plan) final ∧
      VirtualState layout final (loadBEEnding s plan) ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final := by
  induction plan generalizing s m peers with
  | nil =>
    cases peers with
    | nil => exact ⟨m, .nil _, view, fun _ _ => rfl, RAMFrame.refl _ _⟩
    | cons => simp at ticks
  | cons index rest ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer peers =>
      let s' := (loadBEInstruction index).step s
      let affected := applyPeer m peer
      have stable := applyPeer_sys m peer
      have kept := applyPeer_frame m peer
      have projected := applyPeer_view view peer
      have stableStart := system.trans stable
      obtain ⟨fetchAuthority, data⟩ := platform.ram affected s stableStart permissions (metadata.trans kept) projected
      have profile := platform.native affected stableStart
      have pc : s.pc = base + BitVec.ofNat 64 (loadBESitePlan index).offset := ordered.1
      have modulus := (Discv5.LoadBE.RISCV64.site_geometry (load_be_site_member index)).1
      have even : s.pc.toNat % 2 = 0 := by
        rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have fetched := load_be_fetch (load_be_site_member index) pc align fit loaded grant projected profile fetchAuthority
      have compressed := run_currentlyEnabled_zca affected profile.misa
      have decoded := Discv5.LoadBE.RISCV64.decoded_with_extensions affected compressed profile.landing
        (load_be_site_member index)
      have parsed : decodeFetched affected (loadBESitePlan index).encoding.fetchResult =
          some ((loadBESitePlan index).encoding.width, .ok (loadBESitePlan index).instr affected) := by
        cases shape : (loadBESitePlan index).encoding <;>
          simpa [shape, Encoding.fetchResult, Encoding.width, Encoding.decode, decodeFetched] using decoded
      have nextProfile := platform.native _ (stableStart.trans
        (SystemRegistersAgree.setNextPC affected (s.advance (loadBESitePlan index).encoding.width).pc))
      obtain ⟨mid, retired, state, unchanged, frame, effects⟩ := Discv5.Reseed.RISCV64.projectedVirtual
        (bytes := (loadBESitePlan index).encoding.width) projected (load_be_projection index)
        (load_be_valid index) even nextProfile (data _) ordered.2.1
      have run := stepScalar_of_fetch fetched parsed compressed retired
      have writeFrame := frame_widen frame platform.ownsOrdinary
      have memory : s'.mem = s.mem := load_be_step_memory index s
      have projection : VirtualState layout mid s' := state
      have held : SamePermission initial s' := fun a => (permissions a).trans
        (congrArg (fun x : Memory => x.perm a) memory.symm)
      obtain ⟨final, path, native, finalStable, finalFrame⟩ := ih ordered.2.2
        (memory.symm ▸ loaded) (fun o n h => by rw [memory]; exact grant o n h)
        projection (stableStart.trans unchanged) held ((metadata.trans kept).trans writeFrame) peers
        (by simpa using ticks)
      refine ⟨final, .cons projected pc run frame effects path, native, (stable.trans unchanged).trans finalStable,
        (kept.trans writeFrame).trans finalFrame⟩

theorem LoadBENativePath.agrees_without_peers {base : Addr} {initial expected : RegisterMachine}
    {trace : List Discv5.LoadBE.RISCV64.Access}
    (serial : LoadBENativePath base initial trace expected)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {actual : RegisterMachine} {asts : List instruction}
    (schedule : PeerLocalPath layout ordinary initial (List.replicate trace.length none) asts actual) :
    actual = expected := by
  induction serial generalizing asts actual with
  | nil entered =>
    cases schedule
    rfl
  | @cons before next final site rest member retired stable tail ih =>
    change PeerLocalPath layout ordinary before (none :: List.replicate rest.length none) asts actual at schedule
    cases schedule with
    | @cons pre successor ending peer peers ast remaining ran frame scheduled =>
      have same := retired.symm.trans ran
      obtain ⟨_, state⟩ := EStateM.Result.ok.inj same
      subst successor
      exact ih scheduled

theorem scheduled_registered_load_be_for {n : Nat} {base : Addr} {s initial : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {ready start : RegisterMachine}
    {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping}
    (entry : Discv5.LoadBE.RISCV64.Entry mapping ready base n)
    (ordered : LeafLocalPath base s (loadBEFor n))
    (loaded : LoadedImage (readView s.mem layout.observed layout.observed) base)
    (grant : ∀ offset width, offset + width ≤ Discv5.LoadBE.Image.riscv64Bytes.length →
      s.mem.canExec (base + BitVec.ofNat 64 offset) width = true)
    (platform : PeerPlatform layout ordinary start initial)
    (view : VirtualState layout ready s) (system : SystemRegistersAgree start ready)
    (permissions : SamePermission initial s) (metadata : RAMFrame ordinary start ready)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = 7 * n + 4) :
    ∃ final,
      LoadBEObservedPath layout ordinary base ready peers (loadBEFor n) (loadBETrace base s (loadBEFor n)) final ∧
      VirtualState layout final (loadBEEnding s (loadBEFor n)) ∧
      SystemRegistersAgree ready final ∧ RAMFrame ordinary ready final ∧
      ((loadBEEnding s (loadBEFor n)).reg 10#5).toNat =
        Discv5.LoadBE.reference (Discv5.LoadBE.RISCV64.inputBytes mapping (Discv5.LoadBE.RISCV64.pointer ready) n) ∧
      (∀ event ∈ Discv5.LoadBE.RISCV64.callTrace base (Discv5.LoadBE.RISCV64.pointer ready) n,
        Discv5.LoadBE.RISCV64.Granted mapping base ready n event) := by
  obtain ⟨serialOut, trace, serial, length, exactTrace, granted, _, _, value, _⟩ := replay_registered_load_be entry
  have run := load_be_scheduled ordered entry.codeAlignment entry.codeExtent loaded grant
    platform view system permissions metadata
  obtain ⟨plain, plainRun, plainView, _, _⟩ := run (List.replicate trace.length none)
    (by rw [List.length_replicate, length, load_be_for_count])
  have equal := serial.agrees_without_peers plainRun.native
  obtain ⟨final, path, state, stable, frame⟩ := run peers (ticks.trans (load_be_for_count n).symm)
  have allowed : ∀ event ∈ Discv5.LoadBE.RISCV64.callTrace base (Discv5.LoadBE.RISCV64.pointer ready) n,
      Discv5.LoadBE.RISCV64.Granted mapping base ready n event := exactTrace ▸ granted
  refine ⟨final, path, state, stable, frame, ?_, allowed⟩
  have actual : plain.regs.get? .x10 = some ((loadBEEnding s (loadBEFor n)).reg 10#5) := by
    simpa only [Option.map_id] using
      (show (plain.regs.get? .x10).map id = _ from plainView.regs.gprs 10)
  rw [equal] at actual
  rw [← value]
  change ((loadBEEnding s (loadBEFor n)).reg 10#5).toNat = ((serialOut.regs.get? .x10).getD 0).toNat
  rw [actual, Option.getD_some]

theorem scheduled_registered_load_be {base : Addr} {s initial : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {ready start : RegisterMachine}
    {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping}
    (entry : Discv5.LoadBE.RISCV64.Entry mapping ready base 8)
    (ordered : LeafLocalPath base s loadBEPlan)
    (loaded : LoadedImage (readView s.mem layout.observed layout.observed) base)
    (grant : ∀ offset width, offset + width ≤ Discv5.LoadBE.Image.riscv64Bytes.length →
      s.mem.canExec (base + BitVec.ofNat 64 offset) width = true)
    (platform : PeerPlatform layout ordinary start initial)
    (view : VirtualState layout ready s) (system : SystemRegistersAgree start ready)
    (permissions : SamePermission initial s) (metadata : RAMFrame ordinary start ready)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = 60) :
    ∃ final,
      LoadBEObservedPath layout ordinary base ready peers loadBEPlan (loadBETrace base s loadBEPlan) final ∧
      VirtualState layout final (loadBEEnding s loadBEPlan) ∧
      SystemRegistersAgree ready final ∧ RAMFrame ordinary ready final ∧
      ((loadBEEnding s loadBEPlan).reg 10#5).toNat =
        Discv5.LoadBE.reference (Discv5.LoadBE.RISCV64.inputBytes mapping (Discv5.LoadBE.RISCV64.pointer ready) 8) ∧
      (∀ event ∈ Discv5.LoadBE.RISCV64.callTrace base (Discv5.LoadBE.RISCV64.pointer ready) 8,
        Discv5.LoadBE.RISCV64.Granted mapping base ready 8 event) :=
  scheduled_registered_load_be_for (n := 8) entry ordered loaded grant platform view system permissions metadata peers ticks

end Discv5.PacketDecode.RISCV64

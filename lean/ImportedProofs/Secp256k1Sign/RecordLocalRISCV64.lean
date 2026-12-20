import ImportedProofs.Secp256k1Sign.RecordEntryRISCV64
import ImportedProofs.Discv5SendWhoareyouRISCV64.UserProjected
import Proofs.AES128CTR.RISCV64Linked
import ImportedProofs.Discv5ReseedRISCV64.ObservedLocal
import ImportedProofs.Discv5ReseedRISCV64.WholeEffects

namespace Discv5.RecordBuild.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority VirtualData
  WrapperFetchPermission SamePermission PeerWrite PeerPlatform applyPeer NativeEffects fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.LogDistance.RISCV64 (Site Encoding)

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

structure VirtualLocalAt (linked : LinkLayout) (base : Addr) (s : CPU) (site : Site) (op : Crypto.AES128CTR.RISCV64.Op) : Prop where
  member : site ∈ sites linked
  atPC : s.pc = base + BitVec.ofNat 64 site.offset
  projection : aesInstruction (site.encoding.width, site.instr) = some op
  even : s.pc.toNat % 2 = 0
  executable : WrapperFetchPermission s
  bits : instructionBits s.mem s.pc = site.encoding.fetchResult
  width : op.width = site.encoding.width
  valid : Crypto.AES128CTR.RISCV64.validAES op = true
  data : ∀ a ∈ op.accesses s, a.permitted s.mem = true

theorem virtual_local {linked : LinkLayout} {base : Addr} {site : Site} {op : Crypto.AES128CTR.RISCV64.Op}
    {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (atSite : VirtualLocalAt linked base s site op)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (fetch : FetchAuthority layout m s)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance site.encoding.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance site.encoding.width).pc) s) :
    ∃ out, stepScalar.run m = .ok (some site.instr) out ∧
      VirtualState layout out (op.step s) ∧
      SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  have loaded := Discv5.Reseed.RISCV64.fetchWrapper view profile fetch atSite.even atSite.executable
  have compressed := run_currentlyEnabled_zca m profile.misa
  have parsed : decodeFetched m (instructionBits s.mem s.pc) =
      some (site.encoding.width, .ok site.instr m) := by
    rw [atSite.bits]
    have fromImage := decoded m compressed (run_currentlyEnabled_mul m profile.misa)
      ⟨true,run_currentlyEnabled_zmmul m profile.misa⟩ profile.landing atSite.member
    cases shape : site.encoding <;>
      simpa [shape, Encoding.width, Encoding.decode, Encoding.fetchResult, decodeFetched] using fromImage
  have result : Discv5.Reseed.RISCV64.VirtualRetires layout m site.encoding.width site.instr (op.step s) := by
    have matched := atSite.projection
    rw [← atSite.width] at matched nextProfile data ⊢
    exact Discv5.SendWhoareyou.RISCV64.aesProjected view atSite.even atSite.valid nextProfile data
      atSite.data matched
  obtain ⟨next,retired,mapped,stable,framed,effects⟩ := result
  exact ⟨next,stepScalar_of_fetch loaded parsed compressed retired,mapped,stable,framed,effects⟩


inductive LogicalLocalPath (linked : LinkLayout) (base : Addr) : CPU → List Site → CPU → Prop where
  | nil (s) : LogicalLocalPath linked base s [] s
  | cons {s out site tail op}
      (atSite : VirtualLocalAt linked base s site op)
      (rest : LogicalLocalPath linked base (op.step s) tail out) :
    LogicalLocalPath linked base s (site :: tail) out

inductive ScheduledLocal (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (linked : LinkLayout) (base : Addr) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) → List Site → List Access → RegisterMachine → Prop where
  | nil (s) : ScheduledLocal layout ordinary linked base s [] [] [] s
  | cons {before next final peer peers site tail remaining s op}
      (projection : VirtualState layout (applyPeer before peer) s)
      (atSite : VirtualLocalAt linked base s site op)
      (fetch : FetchAuthority layout (applyPeer before peer) s)
      (permissions : VirtualData layout
        (setNextPC (applyPeer before peer) (s.advance site.encoding.width).pc) s)
      (retired : stepScalar.run (applyPeer before peer) = .ok (some site.instr) next)
      (ownWrites : RAMFrame layout.owned (applyPeer before peer) next)
      (effects : NativeEffects (applyPeer before peer) next)
      (rest : ScheduledLocal layout ordinary linked base next peers tail remaining final) :
    ScheduledLocal layout ordinary linked base before (peer :: peers) (site :: tail)
      (fetchGranules s.pc site.encoding.width ++ (op.accesses s).drop 1 ++ remaining) final

theorem ScheduledLocal.nativeEffects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkLayout} {base : Addr} {m final : RegisterMachine} {peers code trace}
    (steps : ScheduledLocal layout ordinary linked base m peers code trace final) : NativeEffects m final := by
  induction steps with
  | nil => exact .refl _
  | cons _ _ _ _ _ _ effects _ ih =>
    exact ((Discv5.Reseed.RISCV64.applyPeer_effects _ _).trans effects).trans ih

def wrapperObservations (s : CPU) : List Site → List Access
  | [] => []
  | site :: rest =>
    match aesInstruction (site.encoding.width, site.instr) with
    | none => []
    | some op => fetchGranules s.pc site.encoding.width ++ (op.accesses s).drop 1 ++
      wrapperObservations (op.step s) rest

theorem LogicalLocalPath.scheduled {linked : LinkLayout} {base : Addr} {s out initial : CPU}
    {sites : List Site} (path : LogicalLocalPath linked base s sites out)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (permissions : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = sites.length) :
    ∃ final, ScheduledLocal layout ordinary linked base m peers sites (wrapperObservations s sites) final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final := by
  induction path generalizing m peers with
  | nil =>
    cases peers with
    | nil => exact ⟨m,.nil _,view,fun _ _ => rfl,RAMFrame.refl _ _⟩
    | cons => simp at ticks
  | @cons s out site tail op first rest ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer peers =>
      let affected := applyPeer m peer
      have stable := Discv5.Reseed.RISCV64.applyPeer_sys m peer
      have kept := Discv5.Reseed.RISCV64.applyPeer_frame m peer
      have projected := Discv5.Reseed.RISCV64.applyPeer_view view peer
      obtain ⟨fetch,data⟩ := platform.ram affected s (system.trans stable) permissions (metadata.trans kept) projected
      obtain ⟨mid,ran,state,unchanged,frame,effects⟩ := virtual_local first projected
        (platform.native affected (system.trans stable)) fetch
        (platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC affected _))) (data _)
      have ordinaryWrites := Discv5.Reseed.RISCV64.frame_widen frame platform.ownsOrdinary
      have tailTicks : peers.length = tail.length := by simpa using ticks
      obtain ⟨final,witness,agreement,endSys,endFrame⟩ := ih state
        ((system.trans stable).trans unchanged) (fun p => (permissions p).trans (op.permissions s p).symm)
        ((metadata.trans kept).trans ordinaryWrites) peers tailTicks
      simp only [wrapperObservations,first.projection]
      exact ⟨final,.cons projected first fetch (data _) ran frame effects witness,
        agreement,(stable.trans unchanged).trans endSys,(kept.trans ordinaryWrites).trans endFrame⟩

def entryPrefix (layout : LinkLayout) : List Site := (sites layout).take 17

def checkedOp (site : Site) :=
  match aesInstruction (site.encoding.width, site.instr) with
  | some op => Crypto.AES128CTR.RISCV64.validAES op && op.width == site.encoding.width
  | none => false

theorem local_supported (layout : LinkLayout) : (sites layout).all checkedOp = true := by
  cases layout <;> decide +kernel

def ordinary (op : Instruction) : Crypto.AES128CTR.RISCV64.Op := .core (.core (.core (.scalar op)))

theorem entry_projection (layout : LinkLayout) :
    (entryPrefix layout).map (fun site => aesInstruction (site.encoding.width, site.instr)) =
      (⟨.addi 5 0 (-4096),2⟩ :: prefixOps).map (some ∘ ordinary) := by
  cases layout <;> decide +kernel

theorem entry_execution (s : CPU) :
    (⟨.addi 5 0 (-4096),2⟩ :: prefixOps).foldl (fun q i => (ordinary i).step q) s = openedState s := by
  have first : (ordinary ⟨.addi 5 0 (-4096),2⟩).step s = afterLui s := by
    change (⟨.addi 5 0 (-4096),2⟩ : Instruction).step s = _
    simp [afterLui,Instruction.step,CPU.reg]
  rw [List.foldl_cons,first]
  rfl

end Discv5.RecordBuild.RISCV64

import ImportedProofs.Secp256k1Sign.WhoRecordEntryRISCV64
import ImportedProofs.Secp256k1Sign.WhoMarkFrame
import ImportedProofs.Secp256k1Sign.WhoPlainRISCV64

import ImportedProofs.Secp256k1Sign.WhoStoredRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}


open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.RecordChange.RISCV64 (projection)

variable {j : Nat} {side : Party} {u : CPU} {pt qt : Vector UInt8 33}
    {a b : PartySpace} {ev : List Copy.RISCV64.Access}
    {other : TranslatedMemory} {memory} {d : Runtime other memory}
    {m' n' z' : RegisterMachine}

open Discv5.SendMessage (Within)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.Reseed.RISCV64 (projectedCPU projectedMemory)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference
variable {keys keys' : SessionKeys} {sig sig' : ByteArray} {v : CPU} {w w' : RegisterMachine}

open Discv5.PacketEncode.RISCV64 (seqPlacement)
open Discv5.SendMessage.RISCV64 (PrefixEffect)
variable {q : Placement} {area : DrawSpace} {link : Hash.RISCV64.LinkedImage}


theorem Running.after_record (h : Running r m u) (kept : Intact r.initial i u)
    (maps : translation p a.seen a.owned = layout) (ram : p.ordinary = ordinary)
    (clear : CopyClear p r.initial i (recordTarget i)) (input : i.Valid)
    (moved : Copied p.physical (ramView p m).read8 (ramView p n).read8 (recordTarget i).base (i.layout.state + 192) (recordSize i))
    (projected : Projected (translation p a.seen a.owned) p.ordinary m n u) :
    Running r n (afterID p a u n) ∧ Intact r.initial i (afterID p a u n) := by
  have view : VirtualState (translation p a.seen a.owned) m u := maps.symm ▸ h.mapped
  have keep (q : Addr) (apart : savedAt r.initial q ∨ i.layout.actions.Contains q ∨
      (r.initial.mem.perm q).x = true) : (afterID p a u n).mem.read8 q = u.mem.read8 q := by
    by_cases seen : a.seen q
    · exact (projected.mapped.ram q seen).symm.trans
        ((moved.frame q (fun k hk => clear q apart _ ((record_target_byte kept.valid input k hk).1))).trans
          (view.ram q seen))
    · simp only [afterID,projection,projectedCPU,projectedMemory,Arm64.Memory.read8,translation,seen,↓reduceIte]
  refine ⟨?_,kept.valid,kept.queue.trans ⟨kept.valid.actions.1,fun q hit => keep q (.inr (.inl hit))⟩,
    fun q hit => (keep q (.inl hit)).trans (kept.saved q hit)⟩
  unfold afterID at keep ⊢
  rw [maps,ram] at projected
  rw [maps] at keep ⊢
  apply h.resume projected
  intro q exec
  rw [← h.permission] at exec
  exact keep q (.inr (.inr exec))

structure RecordRights (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (i : Input) (n : RegisterMachine) : Prop where
  map : translation p a.seen a.owned = layout
  ram : p.ordinary = ordinary
  grant : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (target r.link r.initial.pc .copyRecord) n
  visible : ∀ x, held i x → a.seen x
  unique : ∀ x, held i x → ∀ y, i.layout.scratch.Contains y → p.physical x = p.physical y → x = y
  clear : CopyClear p r.initial i (recordTarget i)

noncomputable def recordResult (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (s : CPU) (z : RegisterMachine) := afterID p a (invoke r .copyRecord .copyRecord s) z

structure AfterRecord (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) (n z : RegisterMachine) (ev : List Copy.RISCV64.Access) : Prop where
  run : Copy.RISCV64.Call (target r.link r.initial.pc .copyRecord) n z ev
  live : Running r z (recordResult r p a s z)
  ready : AtMessage r.initial i j pt keys sig (recordResult r p a s z)

theorem RecordStart.advance (h : RecordStart r i j pt keys sig s m n)
    (rights : RecordRights r p a i n)
    (run : Copy.RISCV64.Call (target r.link r.initial.pc .copyRecord) n z ev) :
    AfterRecord r p a i j pt keys sig s n z ev := by
  have start := h.issued.running
  have view : VirtualState (translation p a.seen a.owned) n (invoke r .copyRecord .copyRecord s) := by
    rw [rights.map]
    exact start.mapped
  obtain ⟨frame,active,ip,data⟩ := h.call.include_record h.choice.data h.kept.valid h.input h.yes
    h.prior view rights.visible rights.unique rights.grant run
  have moved := (h.call.leave view.regs frame.mapped.regs rights.grant run).2.2
  obtain ⟨live,kept⟩ := start.after_record h.kept rights.map rights.ram rights.clear h.input moved frame
  exact ⟨run,live,kept,active,ip,data⟩

theorem RecordStart.pair (x : RecordStart r i j pt keys sig s m n)
    (y : RecordStart d k j qt keys' sig' t m' n')
    (left : RecordRights r p a i n) (right : RecordRights d p b k n')
    (common : Common r d) (pub : SearchPublic i k) (length : recordSize i = recordSize k) :
    ∃ z z' ev, AfterRecord r p a i j pt keys sig s n z ev ∧
      AfterRecord d p b k j qt keys' sig' t n' z' ev ∧ ev.length ≤ 2102 ∧
      invokeEvents r .copyRecord s = invokeEvents d .copyRecord t := by
  have rhs := y.call
  rw [← common.link] at rhs
  have sp : frameSP r.initial = frameSP d.initial := by rw [frameSP,frameSP,common.stack]
  have reg := x.issued.running.mapped.regs
  have same := x.call.same rhs common.pc sp pub length reg y.issued.running.mapped.regs
  have grant := right.grant
  rw [← common.pc,← common.link] at grant
  obtain ⟨z,z',ev,one,two,_,_,bound⟩ := copy_pair left.grant grant same
  rw [common.pc,common.link] at two
  change ev.length = 7 * (Copy.RISCV64.count n).toNat + 2 at bound
  rw [(x.call.args reg).2.2.1] at bound
  change ev.length = 7 * recordSize i + 2 at bound
  have count := x.input.record
  exact ⟨z,z',ev,x.advance left one,y.advance right two,by omega,x.events y common pub⟩

end Discv5.OnWhoareyou.RISCV64

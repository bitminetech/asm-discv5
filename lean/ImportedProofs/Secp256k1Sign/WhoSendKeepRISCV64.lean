import ImportedProofs.Secp256k1Sign.WhoEncoderPairRISCV64
import ImportedProofs.Secp256k1Sign.WhoSendSameRISCV64
import ImportedProofs.Secp256k1Sign.WhoNonceFrame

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


open Discv5.SendPacket.RISCV64 (Entry Completed Transcript privatePhysical OwnsPhysical execution_facts)
open Discv5.RecordChange.RISCV64 (project)
variable {idx : Fin 32} {out out' : PacketEncode.Output} {actual : Nat} {tr : Transcript}
attribute [local irreducible] PacketEncode.reference

theorem send_projection {base : Addr} (view : VirtualState layout m s)
    (entry : Entry p actual m base) (run : Completed base m n tr) :
    Projected layout p.ordinary m n s := by
  have frame := (execution_facts _root_.RISCV64.discv5_action.equal
    _root_.RISCV64.discv5_copy.equal entry run).1.frame
  have kept := frame.stable.1
  have system : SystemRegistersAgree m n := by
    intro r outside
    apply kept.registers
    cases r <;> first | rfl | exact False.elim (by revert outside; decide)
  exact project view run.returned frame.present (kept.registers _ rfl)
    (kept.registers _ rfl) system frame.stable.2
    ⟨kept.effects,kept.tags,kept.choices,kept.cycles⟩

structure SendRights (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (actual : Nat) (i : Input) (m : RegisterMachine) : Prop where
  map : translation p a.seen a.owned = layout
  ram : p.ordinary = ordinary
  visible : ∀ x, held i x ∨ i.layout.actions.Contains x → a.seen x
  apart : ∀ x, held i x ∨ i.layout.actions.Contains x → ¬privatePhysical p m (p.physical x)
  distinct : ∀ x y, i.layout.actions.Contains x → held i y ∨ i.layout.actions.Contains y →
    p.physical x = p.physical y → x = y
  clear : ∀ q, savedAt r.initial q ∨ (r.initial.mem.perm q).x = true →
    a.seen q → ¬OwnsPhysical p m (p.physical q)
  entry : Entry p actual m (target r.link r.initial.pc .send)

structure SendStart (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (actual : Nat) (i : Input) (idx : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (out : PacketEncode.Output) (s : CPU) (m : RegisterMachine) : Prop where
  live : Running r m s
  call : SendCall r.link r.initial i idx.val s
  kept : Intact r.initial i s
  input : i.Valid
  pending : waiting i = some idx.val
  rights : SendRights r p a actual i m
  reference : PacketEncode.reference (packet i idx.val pt keys sig) = .ok out
  data : Sealed i keys out (ramView p m)
  queue : PacketEncode.SameBytes i.mem (ramView p m) i.layout.actions

theorem SendStart.view (h : SendStart r p a actual i idx pt keys sig out s m) :
    VirtualState (translation p a.seen a.owned) m s := by
  rw [h.rights.map]
  exact h.live.mapped

theorem SendStart.args (h : SendStart r p a actual i idx pt keys sig out s m) :
    QueueArgs m p (RequestDispatch.selectSlot i.layout idx) i.send out.wire :=
  h.call.arguments h.kept.valid h.input h.pending h.queue h.live.mapped.regs h.data

theorem SendStart.frame (h : SendStart r p a actual i idx pt keys sig out s m)
    (run : Completed (target r.link r.initial.pc .send) m n tr)
    (q : Addr) (away : savedAt r.initial q ∨ (r.initial.mem.perm q).x = true) :
    (projection layout n s).mem.read8 q = s.mem.read8 q := by
  rw [← h.rights.map]
  by_cases visible : a.seen q
  · have proj := send_projection h.view h.rights.entry run
    have frame := (execution_facts _root_.RISCV64.discv5_action.equal
      _root_.RISCV64.discv5_copy.equal h.rights.entry run).1.frame
    have same := frame.outside _ (h.rights.clear q away visible)
    exact (proj.mapped.ram q visible).symm.trans
      ((congrArg (fun x => Option.getD x 0) same).trans (h.view.ram q visible))
  · simp only [projection,projectedCPU,projectedMemory,Arm64.Memory.read8,translation,visible,↓reduceIte]

end Discv5.OnWhoareyou.RISCV64

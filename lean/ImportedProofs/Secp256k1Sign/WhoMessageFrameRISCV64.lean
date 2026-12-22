import ImportedProofs.Secp256k1Sign.WhoMessageSameRISCV64
import ImportedProofs.Secp256k1Sign.WhoSealedRISCV64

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

open Discv5.RequestMessage.RISCV64 (Entry Completed stack nested inRegion owned)
open Discv5.RecordChange.RISCV64 (project)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64

variable {q : Placement} {tr : List RequestMessage.RISCV64.Access}

theorem message_projection {base} (view : VirtualState layout m s)
    (entry : Entry p m base) (run : Completed base m n tr) :
    Projected layout p.ordinary m n s := by
  have frame := (_root_.RISCV64.discv5_request_message.equal.memorySafety _ _ _ _ _ entry run).2
  have kept := frame.stable.1
  have system : SystemRegistersAgree m n := by
    intro r outside
    apply kept.registers
    cases r <;> first | rfl | exact False.elim (by revert outside; decide)
  exact project view run.2 (fun r _ => frame.slots r) (kept.registers _ rfl)
    (kept.registers _ rfl) system frame.stable.2
    ⟨kept.effects,kept.tags,kept.nondeterminism,kept.cycles⟩

structure MessageRights (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (i : Input) (m : RegisterMachine) : Prop where
  map : translation p a.seen a.owned = layout
  ram : p.ordinary = ordinary
  first : Within ⟨(stack m).base,(stack m).size⟩ i.layout.stack
  second : Within ⟨(nested m).base,(nested m).size⟩ i.layout.stack
  visible : ∀ x, held i x → a.seen x
  unique : ∀ x, held i x → ∀ y, i.layout.stack.Contains y ∨ i.layout.scratch.Contains y →
    p.physical x = p.physical y → x = y
  clear : ∀ q, savedAt r.initial q ∨ i.layout.actions.Contains q ∨ (r.initial.mem.perm q).x = true →
    a.seen q → ¬∃ y, inRegion (owned m) y ∧ p.physical q = p.physical y
  entry : Entry p m (target r.link r.initial.pc .message)

structure MessageStart (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) (m : RegisterMachine) : Prop where
  live : Running r m s
  call : MessageCall r.link r.initial i j s
  kept : Intact r.initial i s
  data : ForMessage i pt keys sig s.mem
  input : i.Valid
  wait : waiting i = some j
  rights : MessageRights r p a i m

theorem MessageStart.view (h : MessageStart r p a i j pt keys sig s m) :
    VirtualState (translation p a.seen a.owned) m s := by
  rw [h.rights.map]
  exact h.live.mapped

theorem MessageStart.args (h : MessageStart r p a i j pt keys sig s m) :
    MessageArgs i j p m ∧ ForMessage i pt keys sig (ramView p m) :=
  h.call.args h.data h.kept.valid h.input h.wait h.view h.rights.visible

theorem MessageStart.frame (h : MessageStart r p a i j pt keys sig s m)
    (run : Completed (target r.link r.initial.pc .message) m n tr)
    (q : Addr) (away : savedAt r.initial q ∨ i.layout.actions.Contains q ∨
      (r.initial.mem.perm q).x = true) :
    (projection layout n s).mem.read8 q = s.mem.read8 q := by
  rw [← h.rights.map]
  by_cases visible : a.seen q
  · have proj := message_projection h.view h.rights.entry run
    have same := (_root_.RISCV64.discv5_request_message.equal.memorySafety _ _ _ _ _ h.rights.entry run).2.outside _
      (h.rights.clear q away visible)
    exact (proj.mapped.ram q visible).symm.trans
      ((congrArg (fun x => Option.getD x 0) same).trans (h.view.ram q visible))
  · simp only [projection,projectedCPU,projectedMemory,Arm64.Memory.read8,translation,visible,↓reduceIte]

end Discv5.OnWhoareyou.RISCV64

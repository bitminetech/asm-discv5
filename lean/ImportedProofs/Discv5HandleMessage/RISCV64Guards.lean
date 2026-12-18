import ImportedProofs.Discv5HandleMessage.RISCV64Limits

namespace Discv5.Copy.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

def DispatchGuard (layout : Placement) (base : Address) (s t : Machine) (trace : List Access) : Prop :=
  ((∀ event ∈ trace, ∀ g ∈ event.granules, Span (codeRegion base) g.1 g.2 ∧
      ∀ j, j < g.2 → layout.executable (g.1 + BitVec.ofNat 64 j)) ∧
    (∀ addr ∈ trace.filterMap Access.read, (input s).Contains addr ∧ layout.readable addr) ∧
    (∀ addr ∈ trace.filterMap Access.write, (output s).Contains addr ∧ layout.writable addr) ∧
    (∀ physical, ¬outputBacking layout s physical → t.mem[physical]? = s.mem[physical]?) ∧
    RAMFrame layout.ordinary s t) ∧
  (∀ mid before after, Retires base s before mid → Retires base mid after t →
    trace = before ++ after →
    ∀ peer byte, layout.ordinary peer → (∀ a, (codeRegion base).Contains a → layout.physical a ≠ peer) →
      (∀ a, (input s).Contains a → layout.physical a ≠ peer) →
      ¬outputBacking layout s peer.toNat →
      Retires base (Discv5.StoreBE.RISCV64.patchRAM mid peer byte) after
        (Discv5.StoreBE.RISCV64.patchRAM t peer byte)) ∧
  (t.sailOutput = s.sailOutput ∧ t.tags = s.tags ∧ t.choiceState = s.choiceState ∧
      t.cycleCount = s.cycleCount ∧ t.regs.get? .cur_privilege = s.regs.get? .cur_privilege)

end Discv5.Copy.RISCV64

namespace Discv5.Requirements.MsgField.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.MsgField.RISCV64
open Discv5.Reference.MsgField
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

def DispatchGuard (mapping : LinuxMapping) (s : Machine) (layout : Layout) (trace : List Observation) : Prop :=
  (∀ read ∈ trace.filterMap Observation.data,
        read.2 = 8 ∧ authorizes (headerExtent s) (recordExtent mapping s layout) read.1 read.2 ∧
        ∀ i < read.2, mapping.readable (read.1 + BitVec.ofNat 64 i)) ∧
      (∀ observation ∈ trace, ∀ (fetch : Address × Nat), fetch ∈ observation.fetches →
        Span (codeExtent s) fetch.1 fetch.2 ∧ ∀ i < fetch.2,
          mapping.executable (fetch.1 + BitVec.ofNat 64 i))

end Discv5.Requirements.MsgField.RISCV64


namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Machine}
open Rlp.Reference (Record itemAt)
variable {c : Driver p base l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}

inductive Guard (c : Driver p base l code d b initial) :
    Part Access → Machine → Event → Machine → Prop where
  | native {ops s t} : Guard c (.native ops) s (.native ops) t
  | copy {s t ys payload dst src n}
      (access : Discv5.Copy.RISCV64.DispatchGuard (OnPong.RISCV64.copyPlacement p) (childPC base .copy) s t ys) :
      Guard c (.copy payload dst src n) s (.copy ys) t
  | field {s t ys fields}
      (access : Discv5.Requirements.MsgField.RISCV64.DispatchGuard (view p s) s (OnPong.shape (table fields)) ys)
      (kept : t.mem = s.mem) :
      Guard c (.field fields) s (.field ys) t
  | decoder {body s t ys} (progress : ParseAudit c body s ys t) :
      Guard c (.decode body) s (.decoder ys) t
  | handler {id xs h s t ys}
      (safe : (selectedService c id xs h s).safe ys t)
      (race : (selectedService c id xs h s).isolated ys t)
      (effects : (selectedService c id xs h s).effects ys t) :
      Guard c (.handle id xs h) s (.handler h ys) t

theorem guarded (op : Part Access) (s : Machine) (e : Event) (t : Machine)
    (checked : Audit c op s e t) : Guard c op s e t := by
  cases checked with
  | native => exact .native
  | copy _ _ _ progress =>
    exact .copy ⟨links.copy.memorySafety _ _ _ _ _ progress.1 progress.2.1,
      links.copy.concurrency _ _ _ _ _ progress.1 progress.2.1,
      links.copy.effects _ _ _ _ _ progress.1 progress.2.1⟩
  | field _ _ entry child _ _ =>
    have reads := (links.field.memorySafety _ _ _ entry).2 _ _ child
    have kept := (links.field.concurrency _ _ _ _ _ _ _ _ _ _ entry entry
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ child child).1
    exact .field reads kept
  | decoder progress => exact .decoder progress
  | handler _ _ _ _ safe race effects _ => exact .handler safe race effects

end Discv5.HandleMessage.RISCV64

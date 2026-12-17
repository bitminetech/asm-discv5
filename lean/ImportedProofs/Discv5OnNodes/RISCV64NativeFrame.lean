import ImportedProofs.Discv5OnNodes.Untouched
import ImportedProofs.Discv5OnNodes.RISCV64Changed
namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}


variable {e : Entry l p base s linked} {f : Entry l p base t linked} {w : Machine}

open Discv5.OnAddNode.RISCV64 (record_at decoded)

open OnNodes (decision applyItem revise delivery_ok RoutingAgreement routing_agreement)
open OnAddNode.RISCV64 (NodeResult)

open OnNodes (Updates FrameEq read_slot lanes word_same)
open NodeAdd (refreshTime)

variable {b z : Machine} {j : Nat} {enr : EthLib.Networking.Enr.Enr}
  {marker bucket : BitVec 8} {ep : ENREndpoint.Endpoint}

open OnNodes (nativeSlot timer timer_apart timer_header Untouched)
open NodeAdd.RISCV64 (Writable writeRegions RegionOwns)

theorem separate_output {a : Address} {area : Region} {start : Address}
    (entry : NodeAdd.RISCV64.Entry p b start enr)
    (write : Writable p b a) (part : ∀ y, area.Contains y → Writable p b y)
    (free : ¬ area.Contains a) : ¬ RegionOwns p area (p.physical a) := by
  rintro ⟨y,hit,eq⟩
  exact entry.platform.backingSeparate y a (fun h => free (h ▸ hit))
    (part y hit) (.inr write) eq

theorem native_frame {choice : NodeAdd.Decision} {start : Address}
    (v : l.Valid) (state : NodeAdd.RISCV64.stateBase p b = l.state)
    (entry : NodeAdd.RISCV64.Entry p b start enr)
    (bound : OnNodes.InTable choice)
    (out : NodeResult p b z enr choice) :
    Untouched l (reader p z) (reader p b) choice := by
  have table : NodeAdd.RISCV64.tableLoan p b = l.table := by
    change (⟨NodeAdd.RISCV64.stateBase p b+2096#64,442*448⟩ : Region) = _
    rw [state]
    rfl
  have addr (k : Nat) : (⟨NodeAdd.slotAddress (NodeAdd.RISCV64.tableView p b) k,448⟩ : Region) =
      nativeSlot l k := by
    change (⟨Reference.NodeCount.slotAddress (NodeAdd.RISCV64.stateBase p b+2096#64) k,448⟩ : Region) = _
    rw [state]
    rfl
  have refresh : NodeAdd.RISCV64.refreshLoan p b = timer l := by
    change (⟨NodeAdd.RISCV64.stateBase p b+168#64,8⟩ : Region) = _
    rw [state]
    rfl
  have stack_free (a : Address) (hit : l.table.Contains a ∨ (timer l).Contains a) :
      ¬ (NodeAdd.RISCV64.stack b).Contains a := by
    rw [← table,← refresh] at hit
    cases hit with
    | inl h => exact fun live => entry.stackApart _ (by simp) a live h
    | inr h => exact entry.outputApart _ (by simp) _ (by simp) a h
  have writable (a : Address) (hit : l.table.Contains a ∨ (timer l).Contains a) :
      Writable p b a := by
    rw [← table,← refresh] at hit
    exact hit.elim (fun h => ⟨_,by simp [writeRegions],h⟩) (fun h => ⟨_,by simp [writeRegions],h⟩)
  have stack (a : Address) (hit : l.table.Contains a ∨ (timer l).Contains a) :=
    separate_output entry (writable _ hit)
      (fun _ h => ⟨NodeAdd.RISCV64.stack b,by simp [writeRegions],h⟩) (stack_free _ hit)
  have slot (k : Nat) (bound : k < 442) (a : Address) (hit : l.table.Contains a)
      (free : ¬(nativeSlot l k).Contains a) :
      ¬ NodeAdd.RISCV64.SlotOwns p b k (p.physical a) := by
    apply separate_output entry (writable _ (.inl hit))
    · rw [addr]
      exact fun _ h => writable _ (.inl (OnNodes.slot_in_table v bound h))
    · rw [addr]; exact free
  have time (a : Address) (hit : l.table.Contains a) :=
    separate_output entry (writable _ (.inl hit))
      (fun _ h => ⟨NodeAdd.RISCV64.refreshLoan p b,by simp [writeRegions],h⟩) (by rw [refresh]; exact timer_apart v hit)
  constructor
  · intro idle a hit
    exact congrArg (fun o => Option.getD o 0) (out.2.2.2 idle _ (stack a hit))
  · intro k tag band endpoint eq a hit free
    have fit := bound
    rw [eq] at fit
    exact congrArg (fun o => Option.getD o 0)
      ((out.2.1 _ _ _ _ eq).2.2 _ (stack a (.inl hit)) (slot k fit a hit free) (time a hit))
  · intro k endpoint eq a hit free
    have fit := bound
    rw [eq] at fit
    exact congrArg (fun o => Option.getD o 0)
      ((out.2.2.1 _ _ eq).2.2 _ (stack a (.inl hit)) (slot k fit a hit free))

end Discv5.NodesRecord.RISCV64

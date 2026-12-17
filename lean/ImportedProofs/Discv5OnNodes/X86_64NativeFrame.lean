import ImportedProofs.Discv5OnNodes.Untouched
import ImportedProofs.Discv5OnNodes.X86_64Changed
namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}


variable {e : Entry l s mode} {f : Entry l t mode} {w : Cpu}

open Discv5.OnAddNode.X86_64 (record_at decoded)

open OnNodes (decision applyItem revise delivery_ok RoutingAgreement routing_agreement)
open OnAddNode.X86_64 (NodeResult)

open OnNodes (Updates FrameEq read_slot lanes word_same)
open NodeAdd (refreshTime)

variable {b z : Cpu} {j : Nat} {enr : EthLib.Networking.Enr.Enr}
  {marker bucket : BitVec 8} {ep : ENREndpoint.Endpoint}

open OnNodes (nativeSlot timer timer_apart timer_header Untouched)
theorem native_frame {choice : NodeAdd.Decision} {g : Grants}
    (v : l.Valid) (state : NodeAdd.X86_64.stateBase b = l.state)
    (entry : NodeAdd.X86_64.Entry g b enr)
    (out : NodeResult b z enr choice) :
    Untouched l (reader z) (reader b) choice := by
  have table : NodeAdd.X86_64.tableLoan b = l.table := by
    change (⟨NodeAdd.X86_64.stateBase b+2096#64,442*448⟩ : Region) = _
    rw [state]
    rfl
  have addr (k : Nat) : (⟨NodeAdd.slotAddress (NodeAdd.X86_64.view b) k,448⟩ : Region) =
      nativeSlot l k := by
    change (⟨Reference.NodeCount.slotAddress (NodeAdd.X86_64.stateBase b+2096#64) k,448⟩ : Region) = _
    rw [state]
    rfl
  have refresh : NodeAdd.X86_64.refreshLoan b = timer l := by
    change (⟨NodeAdd.X86_64.stateBase b+168#64,8⟩ : Region) = _
    rw [state]
    rfl
  have stack_free (a : Address) (hit : l.table.Contains a ∨ (timer l).Contains a) :
      ¬ (NodeAdd.X86_64.stack b).Contains a := by
    rw [← table,← refresh] at hit
    cases hit with
    | inl h => exact entry.portableSeparate _ (by simp) _ (by simp) a h
    | inr h => exact entry.portableSeparate _ (by simp) _ (by simp) a h
  have keep (k : Nat) (ret : z.regs.rax = NodeAdd.slotAddress (NodeAdd.X86_64.view b) k)
      (a : Address) (hit : l.table.Contains a) (free : ¬ (nativeSlot l k).Contains a) :
      (reader z).byte a = (reader b).byte a :=
    out.2.2.2.2 a (stack_free _ (.inl hit)) (by rw [ret,addr];exact free)
      (by rw [refresh];exact timer_apart v hit)
  exact ⟨fun idle a hit => out.2.2.2.1 idle a (stack_free _ hit),
    fun k tag band endpoint eq => keep k (out.2.1 k tag band endpoint eq).1,
    fun k endpoint eq => keep k (out.2.2.1 k endpoint eq).1⟩

end Discv5.NodesRecord.X86_64

import ImportedProofs.Discv5NodesRecord.X86_64SelectPeer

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

variable {g : LookupLoad l s} {w : WriteLoad d s}
    {history : LookupHistory} {action : Option EmitFound.Record}

def Receipt (l : Layout) (s : Cpu) (r : ENRDecode.CheckedRecord)
    (history : LookupHistory) (t : Cpu) (action : Option EmitFound.Record) : Prop :=
  match history with
  | .absent | .known _ => action = none ∧ QueueSame l (reader t) (reader s)
  | .fresh _ events _ =>
    ∃ start b, ((∃ g, EmitFound.X86_64.Entry g l.actions.size start) ∧
      EmitFound.X86_64.Completed start b events) ∧
      QueueSame l (reader start) (reader s) ∧
      Encodes (EmitFound.X86_64.idBytes start) (decodedId r) ∧ EmitFound.X86_64.Result start b r.record ∧
      Action.X86_64.buffer start = l.actions.base ∧
      Action.X86_64.capacity start = l.actions.size ∧
      Action.X86_64.used start = usedAt l (reader s) ∧
      action = (EmitFound.reference l.actions.size (usedAt l (reader s)) (EmitFound.X86_64.idBytes start) r.record) ∧
      QueueSame l (reader t) (reader b)

theorem Receipt.transfer {z : Cpu} (receipt : Receipt l s r history t action)
    (same : QueueSame l (reader z) (reader t)) : Receipt l s r history z action := by
  cases history with
  | absent | known => exact ⟨receipt.1,same.trans receipt.2⟩
  | fresh =>
    obtain ⟨start,b,done,prior,identity,result,buf,cap,used,eq,kept⟩ := receipt
    exact ⟨start,b,done,prior,identity,result,buf,cap,used,eq,same.trans kept⟩

theorem Buffered.queue_before (resume : Buffered d s u r 85)
    (v : l.Valid) (h : HeaderEntry l s) (before : Unchanged l (reader u) (reader s)) :
    QueueSame l (reader (sendEmit l s.rip u)) (reader s) := by
  let c := sendEmit l s.rip u
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [resume.sp]
    exact eq
  have pushed : Linked l u c (sitePC s.rip 87) :=
    congrArg (fun addr => u.mem.writeSize .q addr (sitePC s.rip 87)) link
  generalize hc : sendEmit l s.rip u = child
  change c = child at hc
  rw [hc] at pushed
  have same : DataSame l (reader child) (reader u) :=
    fun a hit => pushed.outside v h.target a (hit.link v)
  exact fun a hit => ((same.unchanged v).trans before) a (.inr (.inr hit))

theorem SearchRun.stable {f : List CandidateFind.X86_64.Access} (run : SearchRun g u t f) :
    Unchanged l (reader t) (reader s) ∧ f.length ≤ CandidateFind.X86_64.bound := by
  obtain ⟨_,_,_,_,bound,_,_,_,_,_,_,_,same⟩ := run
  exact ⟨same,bound⟩

end Discv5.NodesRecord.X86_64

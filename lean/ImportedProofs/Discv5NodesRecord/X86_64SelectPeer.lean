import ImportedProofs.Discv5NodesRecord.X86_64Choice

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

theorem record_run (resume : Buffered d s u r 85)
    (e : FrontLoad d s mode) (g : LookupLoad l s)
    (init : Initial l (reader s) q) (forward : Forward (inputAt l (reader s) q) r)
    (before : Unchanged l (reader u) (reader s)) {idx : Nat} (slot : l.lookupIndex = some idx)
    (unseen : seenAt l (reader u) = false) :
    ∃ t emitted inserted, RecordRun d r g u t emitted inserted := by
  have run := resume.promote e g init forward before slot unseen
  unfold RecordRun
  generalize sendEmit l s.rip u = start at run ⊢
  obtain ⟨entry,b,events,path,done,bound,afterEmit,kept,identity,result,buf,cap,used,limit,row,
    countedPath,afterCount,frame,update,child,t,insertions,tail,ins,len,next,prior,rows,active,_⟩ := run
  exact ⟨t,events,insertions,entry,b,path,done,bound,afterEmit,kept,identity,result,buf,cap,used,
    limit,row,countedPath,afterCount,frame,update,child,tail,ins,len,next,prior,rows,active⟩

theorem Buffered.select_peer (resume : Buffered d s u r 78)
    (e : FrontLoad d s mode) (w : WriteLoad d s)
    (init : Initial l (reader s) q) (forward : Forward (inputAt l (reader s) q) r)
    (before : Unchanged l (reader u) (reader s)) :
    ∃ history out, Selection r w u history out := by
  obtain ⟨path,mem,same,choice⟩ :=
    resume.choose_lookup e.header e.returnSite w.routePC e.valid before forward
  rcases choice with ⟨slot,next,_⟩ | ⟨idx,slot,search⟩
  · exact ⟨_,_,path,mem,same,.absent slot next⟩
  let grants := w.lookup idx slot
  have run := Buffered.inspect init same forward w.routePC search e.valid e.header e.returnSite slot
    grants.findPC grants.find
  obtain ⟨entry,b,trace,send,done,bound,prior,word,value,seen,test,kept,stable,decision⟩ := run
  have visit : SearchRun grants (lookupBranch s.rip u) (findBranch s.rip b) trace :=
    ⟨entry,b,send,done,bound,prior,word,value,seen,rfl,test,kept,stable⟩
  rcases decision with ⟨next,known,_⟩ | ⟨fresh,unseen⟩
  · exact ⟨_,_,path,mem,same,.known slot search visit next known⟩
  obtain ⟨t,emitted,inserted,recorded⟩ := record_run fresh e grants init forward stable slot unseen
  exact ⟨_,_,path,mem,same,.fresh slot search visit fresh unseen recorded⟩

end Discv5.NodesRecord.X86_64

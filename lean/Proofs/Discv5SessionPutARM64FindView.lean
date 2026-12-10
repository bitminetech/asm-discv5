import Requirements.Discv5SessionFindARM64
import Proofs.Discv5SessionPutARM64Args
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind.ARM64

set_option maxRecDepth 4096 in
theorem find_entry_same_view (a b : State) (entry : Entry a)
    (pc : b.pc = a.pc) (sp : b.sp = a.sp) (status : b.status = a.status) (mem : b.mem = a.mem)
    (x0 : b.readReg64 .x0 = a.readReg64 .x0) (x1 : b.readReg64 .x1 = a.readReg64 .x1)
    (x2 : b.readReg64 .x2 = a.readReg64 .x2) (lr : b.readReg64 .lr = a.readReg64 .lr) : Entry b := by
  have hc : context b = context a := by simp only [context,x0]
  have hn : needle b = needle a := x1
  have he : endpoint b = endpoint a := x2
  have hr : returnPC b = returnPC a := lr
  have hs : stack b = stack a := by simp only [stack,sp]
  have hcaller : callerCode b = callerCode a := by simp only [callerCode,pc]
  have hcallee : calleeCode b = calleeCode a := by simp only [calleeCode,pc]
  have ht : table b = table a := by simp only [table,mem,hc]
  have hcontext : contextLoan b = contextLoan a := by simp only [contextLoan,hc]
  have hneedle : needleLoan b = needleLoan a := by simp only [needleLoan,hn]
  have hendpoint : endpointLoan b = endpointLoan a := by simp only [endpointLoan,he]
  have htable : tableLoan b = tableLoan a := by simp only [tableLoan,ht]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [status] using entry.running
  · simpa only [pc,mem] using entry.callerImage
  · simpa only [pc,mem] using entry.calleeImage
  · simpa only [hcaller] using entry.callerValid
  · simpa only [hcallee] using entry.calleeValid
  · simpa only [pc] using entry.calleeBelow
  · simpa only [hcallee,hcaller] using entry.separateCode
  · simpa only [sp] using entry.stackLower
  · simpa only [sp] using entry.stackAligned
  · intro i hi; simpa only [mem,hs] using entry.stackRead i hi
  · simpa only [mem,hs] using entry.stackWrite
  · simpa only [x0] using entry.contextValid
  · simpa only [hendpoint] using entry.endpointValid
  · simpa only [hneedle] using entry.needleValid
  · simpa only [mem,hc] using entry.tableValid
  · simpa only [ht] using entry.tableNonzero
  · simpa only [mem,hc] using entry.contextRead
  · simpa only [mem,hn] using entry.needleRead
  · simpa only [mem,he] using entry.endpointRead
  · intro i hi; simpa only [mem,ht] using entry.markerRead i hi
  · intro i hi occupied; rw [mem,ht] at occupied ⊢; exact entry.identifierRead i hi occupied
  · intro i hi occupied; rw [mem,ht] at occupied ⊢; exact entry.recordEndpointRead i hi occupied
  · simpa only [hcaller,hs] using entry.stackCaller
  · simpa only [hcallee,hs] using entry.stackCallee
  · simpa only [hcontext,hs] using entry.stackContext
  · simpa only [hneedle,hs] using entry.stackNeedle
  · simpa only [hendpoint,hs] using entry.stackEndpoint
  · simpa only [htable,hs] using entry.stackTable
  · simpa only [hcaller,hcallee,hr] using entry.returnOutside
  · simpa only [hr] using entry.returnAligned
  · simpa only [mem,hr] using entry.returnExecutable

/-- The lookup call view formed entirely from entry registers and the public
function image base. The outer prologue occupies 96 stack bytes. -/
def findEntryProxy (base : Address) (s : State) : State :=
  { ((s.writeReg64 .lr (sitePC base (15 : Site)+4#64)).setPC (sitePC base (15 : Site)+(-236#64))) with
    sp := (Discv5.Bucket.ARM64.stack s).base }

theorem find_proxy_from_entry {base : Address} (s v : State)
    (pc : v.pc = sitePC base (15 : Site)) (sp : v.sp = (Discv5.Bucket.ARM64.stack s).base)
    (status : v.status = s.status)
    (x0 : v.readReg64 .x0 = s.readReg64 .x0) (x1 : v.readReg64 .x1 = s.readReg64 .x1)
    (x2 : v.readReg64 .x2 = s.readReg64 .x2)
    (entry : Entry (findEntryProxy base s)) :
    Entry (((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-236#64))).setMem s.mem) := by
  apply find_entry_same_view (findEntryProxy base s) _ entry
  · simp [findEntryProxy,State.setPC,State.setMem,State.writeReg64,pc]
  · simp [findEntryProxy,State.setPC,State.setMem,State.writeReg64,sp]
  · simp [findEntryProxy,State.setPC,State.setMem,State.writeReg64,status]
  · simp [findEntryProxy,State.setPC,State.setMem,State.writeReg64]
  · simpa [findEntryProxy,State.setPC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using x0
  · simpa [findEntryProxy,State.setPC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using x1
  · simpa [findEntryProxy,State.setPC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using x2
  · simp [findEntryProxy,State.setPC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pc]
end Discv5.SessionPut.ARM64

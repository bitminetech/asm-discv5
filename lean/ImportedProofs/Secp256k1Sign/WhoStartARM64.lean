import ImportedProofs.Secp256k1Sign.WhoLookupARM64
import ImportedProofs.Secp256k1Sign.RecordChangeReturnARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RequestFind.ARM64 (context slotData needle table)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)

set_option maxHeartbeats 5500000
set_option maxRecDepth 54000

def toLookup (l : LinkLayout) (s : State) :=
  runDecoded (block l (.call .findRequest)) (runDecoded (block l (.args .findRequest)) s)

def target (l : LinkLayout) (base : Address) (e : Edge) :=
  base + BitVec.ofInt 64 (targetOffset l e)

theorem entry_shape (l : LinkLayout) (s : State) (access : SaveAccess s) :
    let t := toLookup l s
    t.pc = target l s.pc .findRequest ∧ t.readReg64 .lr = s.pc + 40 ∧
      t.sp = s.sp - 96 ∧ t.readReg64 (.gpr 28) = s.readReg64 .x0 ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x0 + 152 ∧
      t.mem = Crypto.HMACSHA256.ARM64.frameMem s 96 ∧ t.status = s.status := by
  let u := runDecoded prepare s
  have opened := open_frame s access
  rw [toLookup,open_decoded]
  have call : runDecoded (block l (.call .findRequest)) u =
      (u.writeReg64 .lr (u.pc + 4)).setPC (target l s.pc .findRequest) :=
    call_effect l .findRequest s.pc u opened.pc
  rw [call]
  refine ⟨rfl,?_,opened.stack,opened.scratch,opened.context,opened.needle,opened.memory,opened.live⟩
  change (runDecoded prepare s).pc + 4 = s.pc + 40
  rw [opened.pc,BitVec.add_assoc]
  rfl

structure Launch (l : LinkLayout) (s : State) (i : Input) : Prop where
  save : SaveAccess s
  arg : s.readReg64 .x0 = i.layout.scratch.base
  find : RequestFind.ARM64.Entry (toLookup l s)
  state : (toLookup l s).mem.read64 (i.layout.scratch.base + 8) = i.layout.state
  data : SearchView i (slotData (toLookup l s)) (RequestFind.ARM64.request (toLookup l s))

theorem Launch.loan {l : LinkLayout} {s : State} {i : Input} (h : Launch l s i) :
    Lookup.EntryLoan () (target l s.pc .findRequest) (s.sp - 96) (s.pc + 40) i (toLookup l s) := by
  obtain ⟨pc,link,stack,_,a,b,_⟩ := entry_shape l s h.save
  have ctx : context (toLookup l s) = i.layout.scratch.base + 8 := by rw [context,a,h.arg];rfl
  refine ⟨h.find,pc,stack,link,ctx,?_,?_,h.data⟩
  · rw [needle,b,h.arg]
  · rw [table,ctx,h.state]

theorem exit_decoded (l : LinkLayout) : block l .exit = RecordChange.ARM64.leave := rfl

end Discv5.OnWhoareyou.ARM64

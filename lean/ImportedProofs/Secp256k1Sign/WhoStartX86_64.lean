import ImportedProofs.Secp256k1Sign.WhoLookupX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeReturnX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RequestFind.X86_64 (context slotData needle table continuation Authority)

set_option maxRecDepth 60000
set_option maxHeartbeats 5400000

def target (l : LinkLayout) (base : Val) (e : Edge) := base + BitVec.ofInt 64 (targetOffset l e)

def toLookup (l : LinkLayout) (s : Cpu) :=
  execute (block l (.call .findRequest)) (execute (block l (.args .findRequest)) s)

theorem entry_shape (l : LinkLayout) (s : Cpu) (live : s.ms = none)
    (entry : canonical (target l s.rip .findRequest) = true) :
    let t := toLookup l s
    t.rip = target l s.rip .findRequest ∧ continuation t = s.rip + 29 ∧
      t.regs.rsp = s.regs.rsp - 64 ∧ t.regs.r15 = s.regs.rdi ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rdi + 152 ∧
      t.mem = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).writeSize .q (s.regs.rsp - 64) (s.rip + 29) ∧
      t.ms = none := by
  let u := execute prepare s
  have o := open_frame s live
  rw [toLookup,open_decoded]
  have call : execute (block l (.call .findRequest)) u = enter l .findRequest s.rip u :=
    call_effect l .findRequest s.rip u o.live o.pc entry
  rw [call]
  have stack : u.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [show u.regs.get .rsp = _ from o.stack,BitVec.sub_sub]
    rfl
  refine ⟨rfl,?_,stack,o.scratch,o.context,o.needle,?_,o.live⟩
  · exact Crypto.X86_64.read64_write64 _ _ _
  · change u.mem.writeSize .q (u.regs.get .rsp - 8#64) (s.rip + 29) = _
    rw [stack,show u.mem = _ from o.memory]

structure Launch (a : Authority) (l : LinkLayout) (s : Cpu) (i : Input) : Prop where
  live : s.ms = none
  targetOK : canonical (target l s.rip .findRequest) = true
  arg : s.regs.rdi = i.layout.scratch.base
  find : RequestFind.X86_64.Entry a (toLookup l s)
  state : (toLookup l s).mem.readSize .q (i.layout.scratch.base + 8) = i.layout.state
  data : SearchView i (slotData (toLookup l s)) (RequestFind.X86_64.request (toLookup l s))

theorem Launch.loan {a : Authority} {l : LinkLayout} {s : Cpu} {i : Input} (h : Launch a l s i) :
    Lookup.EntryLoan a (target l s.rip .findRequest) (s.regs.rsp - 64) (s.rip + 29) i (toLookup l s) := by
  obtain ⟨pc,link,stack,_,x,y,_⟩ := entry_shape l s h.live h.targetOK
  have ctx : context (toLookup l s) = i.layout.scratch.base + 8 := by rw [context,x,h.arg];rfl
  refine ⟨h.find,pc,stack,link,ctx,?_,?_,h.data⟩
  · rw [needle,y,h.arg]
  · rw [table,ctx,h.state]

theorem exit_decoded (l : LinkLayout) : block l .exit = RecordChange.X86_64.leave := rfl

end Discv5.OnWhoareyou.X86_64

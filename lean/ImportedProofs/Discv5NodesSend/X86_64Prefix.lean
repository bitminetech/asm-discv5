import ImportedProofs.Discv5NodesSend.X86_64Word

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

def headerAuthority (a : MsgFinish.X86_64.Authority) : RLPHeader.X86_64.Authority :=
  ⟨a.readable,a.writable,a.executable⟩

variable {a : Id} {value : Word}

structure HeaderArgs (l : Layout) (a : Id) (value : Word) (s : Cpu) : Prop extends AtChild l s where
  ptr : s.regs.rdi = atField l a.length
  valueEq : s.regs.rsi = value
  isList : s.regs.rdx = 192#64

theorem HeaderArgs.output (h : HeaderArgs l a value s) :
    RLPHeader.X86_64.output s = ⟨atField l a.length,(RLPHeader.reference value 192#64).length⟩ := by
  rw [RLPHeader.X86_64.output,RLPHeader.X86_64.result,h.ptr,h.valueEq,h.isList]

structure HeaderMapping (auth : MsgFinish.X86_64.Authority) (s : Cpu) (image : Address → Prop) : Prop where
  loaded : RLPHeader.X86_64.ImageLoaded s.rip s.mem
  valid : (RLPHeader.X86_64.code s).Valid
  text : ∀ q, (RLPHeader.X86_64.code s).Contains q → image q
  back : canonical (s.regs.rsp + 8#64) = true
  long : canonical (s.rip + 16#64) = true
  loop : canonical (s.rip + 46#64) = true
  resume : canonical (RLPHeader.X86_64.continuation s) = true
  fetch : ∀ q, (RLPHeader.X86_64.code s).Contains q → auth.executable q
  write : ∀ q, (RLPHeader.X86_64.output s).Contains q → auth.writable q
  read : ∀ q, (RLPHeader.X86_64.returnSlot s).Contains q → auth.readable q
  outside : ¬ (RLPHeader.X86_64.code s).Contains (RLPHeader.X86_64.continuation s)
  exec : auth.executable (RLPHeader.X86_64.continuation s)

theorem header_entry (g : Space l i r code) (h : HeaderArgs l a value s)
    (grant : Slice l code a (RLPHeader.reference value 192#64)) (m : HeaderMapping auth s code) :
    RLPHeader.X86_64.Entry (headerAuthority auth) s := by
  refine ⟨h.live,m.loaded,Or.inr h.isList,m.valid,?_,?_,h.slot g,?_,?_,h.align g,h.direction,m.back,
    m.long,m.loop,m.resume,m.fetch,m.write,m.read,m.outside,m.exec⟩
  · rw [h.output]; exact grant.inside.1
  · rw [h.output]; exact grant.endOK
  · rw [h.output]; exact grant.separate m.text
  · rw [h.output,RLPHeader.X86_64.returnSlot,h.sp]
    intro q hit out
    exact grant.stack _ (.inl (return_in g h.arch hit)) out

theorem header_effect {a : Id} {value : Word} {xs} (checked : Equal RLPHeader.X86_64.requirements)
    (h : HeaderArgs l a value s) (grant : Slice l code a (RLPHeader.reference value 192#64))
    (entry : RLPHeader.X86_64.Entry (headerAuthority auth) s)
    (run : RLPHeader.X86_64.Completed s t xs) :
    t.regs.rax = atField l (a ++ (RLPHeader.reference value 192#64)).length ∧
    Appended l code a (RLPHeader.reference value 192#64) (byteView s.mem) (byteView t.mem) := by
  have safe := checked.memorySafety (headerAuthority auth) s t xs entry run
  have outcome := checked.reference (headerAuthority auth) s t xs entry run
  dsimp only at outcome
  rw [h.valueEq,h.isList,RLPHeader.ethlibReference_eq _ _ (Or.inr rfl)] at outcome
  obtain ⟨written,result⟩ := outcome
  rw [h.output] at result written
  refine ⟨?_,?_,?_⟩
  · rw [← advance]
    exact result
  · exact read_after_write grant (s := s) written
  · intro q _ _ miss
    exact safe.2 q (by rw [h.output]; exact miss)

end Discv5.NodesSend.X86_64

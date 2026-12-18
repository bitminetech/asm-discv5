import Proofs.Discv5ShellOpenX86_64MacOSBound

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellOpen.Linux (allocated)

variable {owner : Nat} {r : ResourceState}

open Discv5.ShellReceive.X86_64.Linux (lea)

def throughName (s : Cpu) (ep : UDPEndpoint) (c : Exchange) :=
  throughBind s ep c ++ [record s ep c .name]

def named (s : Cpu) (c : Exchange) (m : Mem) :=
  applyWrites m (c.name.patch ⟨localBase s,localBase s + 128,0⟩)

def NameMemory (s u : Cpu) (c : Exchange) : Prop :=
  ∃ m, ∀ a, (workArea s).Contains a → u.mem.read a = (named s c m).read a

theorem nameMemory (e : Entry g ep s)
    (args : arguments (gate s t flags .name) .name = asked s ep c .name) :
    NameMemory s (finish s t c flags .name) c := by
  refine ⟨(gate s t flags .name).mem, ?_⟩
  intro a inside
  change ((edited s t c flags .name).mem.writeSize .d host.tls
    ((errno c .name).zeroExtend 64)).read a = _
  rw [(tlsStore e _ _).caller e (by simp) (workInFrame inside)]
  simp only [edited,args]; rfl

theorem nameCall (e : Entry g ep s) (p58 : Path ep s c flags t v 58 n log)
    (fd : t.regs.r13 = (allocated c.replies).fd) (tls : TLS t) (unused : .name ∉ visited log) :
    ∃ z, Path ep s c flags z v 63 (n+13) (log ++ [record s ep c .name]) ∧
      z.regs.r13 = (allocated c.replies).fd ∧ TLS z ∧
      z.regs.rax.truncate 32 = (returned c .name).truncate 32 ∧
      Errno z = errno c .name ∧ NameMemory s z c := by
  obtain ⟨u, p59, regs, stored⟩ := p58.storeDword e 59 128 128 rfl
  have p60 := p59.move e 60 (.mov .d (.reg .rdi) (.reg .r13)) 3 .rdi _ rfl
    (descriptorArg _ p59.work.live)
  have p61 := p60.move e 61 (.mov .q (.reg .rsi) (.reg .rsp)) 3 .rsi _ rfl
    (moveRegister _ p60.work.live _ _ _)
  have p62 := p61.move e 62 (lea .rdx .rsp 128) 8 .rdx _ rfl
    (moveAddress _ p61.work.live _ _ _ _)
  have handle : u.regs.r13 = (allocated c.replies).fd := by rw [regs,fd]
  have saved : u.regs.r15 = host.tls := by rw [regs]; exact tls
  have args {m : Cpu} (w : Working s m v)
      (a : m.regs.rdi = (u.regs.r13.truncate 32).zeroExtend 64) (b : m.regs.rsi = u.regs.rsp)
      (d : m.regs.rdx = u.regs.rsp + 128#64) (mem : m.mem = u.mem) :
      arguments (gate s m flags .name) .name = asked s ep c .name := by
    rw [arguments,gate_rdi,gate_rsi,gate_rdx,a,b,d,handle,p59.work.stack,
      gate_word e w flags .name 128 (by decide),mem,stored]
    simp [asked,request,scratch,BitVec.zeroExtend,BitVec.truncate,BitVec.setWidth_setWidth_of_le]
  have passed := args p62.work rfl rfl rfl rfl
  have call := p62.issue .name e unused passed
  exact ⟨_,call,(gate_r13 s _ flags .name).trans handle,(gate_r15 s _ flags .name).trans saved,
    low _ _ _ _ _,readTLS _ _ _ _ _,nameMemory e passed⟩

theorem nameProjection (bound : Bound ep s c flags) :
    (reference .macos ep c.replies).output =
      (inspectName .macos c.replies (allocated c.replies)).output ∧
    nativeTrace (scratch s) ep c = throughName s ep c ++
      (match c.replies.name with
       | .error _ => [record s ep c .close]
       | .ok _ => []) := by
  obtain ⟨out, log⟩ := configuredResult bound.1
  rw [out, log]
  cases reply : c.replies.name <;>
    simp only [throughName, throughBind, bindSocket, afterBind, bound.2.1, reply, issue,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, and_self]

end Discv5.ShellOpen.X86_64.MacOS

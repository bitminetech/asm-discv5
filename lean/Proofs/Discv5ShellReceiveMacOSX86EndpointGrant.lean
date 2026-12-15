import Proofs.Discv5ShellReceiveMacOSX86SenderFrame

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellEndpoint.X86_64 (Entry code inputRegion outputRegion returnSlot)
open Discv5.Zero.X86_64 (Grants)
open Discv5.Baseline (Region)
open Discv5.ShellReceive (ReceiveRequest Datagram senderCapacity)

namespace Sender

def text (s : Cpu) : Region :=
  ⟨LocalCall.target s.rip .endpoint,(Discv5.ShellEndpoint.X86_64.image .macos).length⟩
def source (s : Cpu) : Region := ⟨s.regs.rsp - 264 + 16,24⟩
def target (s : Cpu) : Region := ⟨s.regs.rdx + 16,32⟩
def stack (s : Cpu) : Region := ⟨s.regs.rsp - 264 - 8,8⟩
def link (s : Cpu) := LocalCall.link s.rip .endpoint

structure Layout (s : Cpu) (g : Grants) : Prop where
  textValid : (text s).Valid
  sourceValid : (source s).Valid
  targetValid : (target s).Valid
  stackValid : (stack s).Valid
  aligned : (s.regs.rsp - 264 - 8).toNat % 16 = 8
  resumed : canonical (s.regs.rsp - 264) = true
  exec : ∀ a, (text s).Contains a → g.executable a ∧ canonical a = true
  read : ∀ a, (source s).Contains a ∨ (stack s).Contains a → g.readable a ∧ canonical a = true
  write : ∀ a, (target s).Contains a → g.writable a ∧ canonical a = true
  codeApart : (text s).Disjoint (target s)
  sourceApart : (source s).Disjoint (target s)
  stackApart : (stack s).Disjoint (target s)
  outside : ¬(text s).Contains (link s)
  canonicalLink : canonical (link s) = true
  executableLink : g.executable (link s)

theorem entry {s v : Cpu} {g : Grants} (grants : Layout s g)
    (image : EndpointImage s v.mem) (pc : v.rip = LocalCall.target s.rip .endpoint)
    (live : v.ms = none) (sp : v.regs.rsp = s.regs.rsp - 264 - 8)
    (arg : v.regs.rdi = s.regs.rsp - 264 + 16) (dest : v.regs.rsi = s.regs.rdx + 16)
    (ret : Discv5.ShellEndpoint.X86_64.continuation v = link s) :
    Entry .macos g v := by
  have c : code .macos v = text s := by unfold code text; rw [pc]
  have i : inputRegion v = source s := by
    unfold inputRegion Discv5.ShellEndpoint.X86_64.input source; rw [arg]
  have o : outputRegion v = target s := by
    unfold outputRegion Discv5.ShellEndpoint.X86_64.output target; rw [dest]
  have r : returnSlot v = stack s := by unfold returnSlot stack; rw [sp]
  constructor
  · rw [pc]; exact image
  · exact live
  · rw [c]; exact grants.textValid
  · rw [i]; exact grants.sourceValid
  · rw [o]; exact grants.targetValid
  · rw [r]; exact grants.stackValid
  · rw [sp]; exact grants.aligned
  · rw [sp]
    change canonical (s.regs.rsp - 264 - 8 + 8) = true
    rw [BitVec.sub_add_cancel]; exact grants.resumed
  · rw [c]; exact grants.exec
  · rw [i,r]; exact grants.read
  · rw [o]; exact grants.write
  · rw [c,o]; exact grants.codeApart
  · rw [i,o]; exact grants.sourceApart
  · rw [r,o]; exact grants.stackApart
  · rw [c,ret]; exact grants.outside
  · rw [ret]; exact grants.canonicalLink
  · rw [ret]; exact grants.executableLink

end Sender

theorem endpoint_grant {s r : Cpu} {g : Grants}
    (layout : Sender.Layout s g)
    (pc : r.rip = pcAt s.rip 154) (live : r.ms = none)
    (sp : r.regs.rsp = s.regs.rsp - 264) (dest : r.regs.r12 = s.regs.rdx)
    (exec : canonical (LocalCall.target s.rip .endpoint) = true)
    (image : EndpointImage s r.mem) (apart : EndpointProtected s (WordApart (r.regs.rsp - 8))) :
    Entry .macos g (senderChild r) := by
  obtain ⟨start,ret,mem,arg,_⟩ := sender_link pc live exec
  obtain ⟨delta,_,active,stack,source,_,_,_⟩ := sender_call_state r live
  have site : (senderCallState r).rip = pcAt s.rip LocalCall.endpoint.slot := by
    rw [delta,pc]
    change s.rip + 788#64 + 18#64 = s.rip + 806#64
    simp [BitVec.add_assoc]
  obtain ⟨_,slot,_,running,_⟩ := local_call .endpoint s.rip _ site active exec
  apply Sender.entry layout _ start running _ _ _ ret
  · rw [mem]; exact image.preserved fun i hi => (apart i hi).read _ _
  · exact slot.trans (congrArg (· - 8) (stack.trans sp))
  · have raw := Discv5.Bucket.X86_64.call_effect _ LocalCall.endpoint.displacement active
      (by rwa [site,local_call_target])
    rw [senderChild,(local_call_encoded .endpoint).1,raw]
    exact source.trans (congrArg (· + 16) sp)
  · exact arg.trans (congrArg (· + 16) dest)

end Discv5.ShellReceive.MacOS.X86_64

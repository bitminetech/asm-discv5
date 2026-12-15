import Proofs.Discv5ShellReceiveMacOSX86ThroughSelect

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Cleanup

open Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}

variable {base stop : Val}


open Discv5.Bucket.X86_64 (push_effect pop_effect read_write_word)
variable {stack : Val} {fd : UInt32}


structure OutsideFrame (p : ProcessView) (stack z : Val) : Prop where
  spill : WordApart (stack-8) z
  link : WordApart (stack-8-8) z
  tls : ApartBytes p.errnoAddress z 4

structure Scratch (base : Val) (p : ProcessView) (stack : Val) : Prop where
  text : ∀ i < linkedBody.length, OutsideFrame p stack (base+BitVec.ofNat 64 i)
  code : ∀ i ∈ intelImages, ∀ n < i.trampolineCode.length,
    OutsideFrame p stack (rebaseAddress base i.trampoline+BitVec.ofNat 64 n)
  slots : ∀ i ∈ intelImages, ∀ n < 8,
    OutsideFrame p stack (rebaseAddress base i.pointerSlot+BitVec.ofNat 64 n)
  ret : ∀ i < 8, OutsideFrame p stack (stack+BitVec.ofNat 64 i)
  tls : ∀ i < 8, ApartBytes p.errnoAddress (stack-8+BitVec.ofNat 64 i) 4

def Changes (p : ProcessView) (stack : Val) (m n : Mem) :=
  ∀ z, OutsideFrame p stack z → n.read z = m.read z

theorem Scratch.disjoint (a : Scratch base process stack) : ImportDisjoint base (stack-8-8) :=
  ⟨fun i h n k => (a.code i h n k).link,fun i h n k => (a.slots i h n k).link⟩

theorem Point.after (h : Point base exports u pc) (a : Scratch base process stack)
    (d : Changes process stack u.mem v.mem) (live : v.ms = none)
    {next : Nat} (pos : v.rip = base+BitVec.ofNat 64 next) : Point base exports v next :=
  ⟨live,fun i hi => (d _ (a.text i hi)).trans (h.image i hi),
    imports_preserved h.imports (fun i hi n hn => d _ (a.code i hi n hn))
      (fun i hi n hn => d _ (a.slots i hi n hn)),pos⟩

structure FreeABI where
  abi : NativeVolatile
  value : Val
  errno : UInt32

def FreeABI.reply (r : FreeABI) (p : ProcessView) (m : Mem) : Return :=
  ⟨r.value,setErrno p m r.errno⟩

def savedFD (u : Cpu) := u.mem.writeSize .q (u.regs.rsp-8) u.regs.rdi

def afterFree (base : Val) (p : ProcessView) (u : Cpu) (r : FreeABI) :=
  setErrno p ((savedFD u).writeSize .q (u.regs.rsp-8-8) (base+936)) r.errno

theorem before_delta (p : ProcessView) (u : Cpu) :
    Changes p u.regs.rsp u.mem (savedFD u) :=
  fun _ h => h.spill.read u.mem u.regs.rdi

theorem free_delta (base : Val) (p : ProcessView) (u : Cpu) (r : FreeABI) :
    Changes p u.regs.rsp u.mem (afterFree base p u r) :=
  fun z h => (writeN_outside ((savedFD u).writeSize .q (u.regs.rsp-8-8) (base+936))
    p.errnoAddress z (r.errno.toBitVec.zeroExtend 64) 4 h.tls).trans
    ((h.link.read (savedFD u) (base+936)).trans (before_delta p u _ h))

theorem recover (a : Scratch base process u.regs.rsp) (r : FreeABI) :
    (afterFree base process u r).readSize .q (u.regs.rsp-8) = u.regs.rdi ∧
    (afterFree base process u r).readSize .q u.regs.rsp = u.mem.readSize .q u.regs.rsp := by
  refine ⟨?_,read_word_unchanged _ fun i hi => free_delta base process u r _ (a.ret i hi)⟩
  have same : (afterFree base process u r).readSize .q (u.regs.rsp-8) =
      ((savedFD u).writeSize .q (u.regs.rsp-8-8) (base+936)).readSize .q (u.regs.rsp-8) :=
    read_word_unchanged _ fun i hi => writeN_outside
      ((savedFD u).writeSize .q (u.regs.rsp-8-8) (base+936)) process.errnoAddress
      (u.regs.rsp-8+BitVec.ofNat 64 i) (r.errno.toBitVec.zeroExtend 64) 4 (a.tls i hi)
  exact same.trans ((push_top (savedFD u) (u.regs.rsp-8) (base+936)).trans (read_write_word _ _ _))

end Cleanup

end Discv5.ShellReceive.MacOS.X86_64

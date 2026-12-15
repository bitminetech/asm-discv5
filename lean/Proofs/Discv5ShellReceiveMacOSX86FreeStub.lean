import Proofs.Discv5ShellReceiveMacOSX86NestedDispatch

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Cleanup (freeImage freeArgs free_member free_link)
open Discv5.Bucket.X86_64 (read_write_word)

def freeStub (u : Cpu) := beforeService freeImage (freeArgs u)

theorem free_stub (code : Cleanup.Code base stop) (live : u.ms = none) (site : u.rip = base+927) :
    freeStub u =
      ((freeArgs u).push .q (base+936)).setRip (rebaseAddress base freeImage.trampoline) := by
  have pos : (freeArgs u).rip = base + BitVec.ofNat 64 freeImage.callOffset := by
    change u.rip+4 = base+931
    rw [site,BitVec.add_assoc];rfl
  rw [freeStub,beforeService,import_execution base freeImage (freeArgs u) live pos
    (code.target _ free_member),if_neg (by decide : freeImage.callOffset ≠ 937),free_link]

theorem free_stub_ready (code : Cleanup.Code base stop) (e : Cleanup.Point base exports u 927)
    (space : Cleanup.Scratch base p u.regs.rsp) :
    Binding.Ready base (exports freeImage.symbol) freeImage (freeStub u) := by
  have delta : Cleanup.Changes p u.regs.rsp u.mem (freeStub u).mem := by
    rw [free_stub code e.live e.site]
    exact fun z h => (h.link.read (Cleanup.savedFD u) (base+936)).trans (Cleanup.before_delta p u z h)
  have post : ResolvedImports base exports (freeStub u).mem :=
    imports_preserved e.imports (fun i m j hj => delta _ (space.code i m j hj))
      (fun i m j hj => delta _ (space.slots i m j hj))
  refine ⟨free_member,?_,post.callable _ free_member,?_,post.trampoline _ free_member,
    post.pointer _ free_member⟩
  · rw [free_stub code e.live e.site];exact e.live
  rw [free_stub code e.live e.site];rfl

theorem free_stub_overlay (code : Cleanup.Code base stop) (e : Cleanup.Point base exports u 927)
    (edits : ByteEdits) :
    let t := freeStub (changeBytes edits u)
    let v := freeStub u
    t.ms = v.ms ∧ t.rip = v.rip ∧ Binding.Arguments v t .releaseSet ∧
      Binding.SameBytes (Binding.overlay (Binding.trim u.regs.rsp edits) v.mem) t.mem := by
  dsimp only
  rw [free_stub code e.live e.site,edited_state,
    free_stub (u := {u with mem := Binding.overlay edits u.mem}) code e.live e.site]
  generalize rebaseAddress base freeImage.trampoline = pc
  refine ⟨rfl,rfl,⟨rfl,?_,rfl,?_⟩,?_⟩
  · change ((Cleanup.savedFD {u with mem := Binding.overlay edits u.mem}).writeSize .q (u.regs.rsp-8-8) (base+936)).readSize .q (u.regs.rsp-8-8) =
      ((Cleanup.savedFD u).writeSize .q (u.regs.rsp-8-8) (base+936)).readSize .q (u.regs.rsp-8-8)
    rw [read_write_word,read_write_word]
  · intro abi r
    simp only [resume,nativeReturn,Cpu.setRip,Cpu.push,Cpu.writeMem,Cpu.setReg,Regs.get,Regs.set,Value.writeView,freeArgs,Bool.false_eq_true,if_false,read_write_word]
  have same := Binding.spill_overlay edits u.mem u.regs.rsp u.regs.rdi (base+936)
  unfold Binding.spills at same
  rw [show u.regs.rsp-16 = u.regs.rsp-8-8 by rw [BitVec.sub_sub];rfl] at same
  exact same

end Timer

end Discv5.ShellReceive.MacOS.X86_64

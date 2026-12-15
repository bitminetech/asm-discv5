import Proofs.Discv5ShellReceiveMacOSX86SpillOverlay
import Proofs.Discv5ShellReceiveMacOSX86FreeCall

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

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


open Cleanup (freeArgs freeImage free_link free_member)
open Discv5.Bucket.X86_64 (push_effect)

theorem edited_state (u : Cpu) (edits : ByteEdits) :
    changeBytes edits u = {u with mem := Binding.overlay edits u.mem} := by
  induction edits generalizing u with
  | nil => rfl
  | cons w ws ih => exact ih (patch u w.1 w.2)

theorem LoadedAt.image (h : LoadedAt s u exports l) (a : LoadArea watch s p)
    (code : loaded u.mem s.rip linkedBody) :
    loaded (changeBytes l.writes u).mem s.rip linkedBody := by
  intro j hj
  apply Eq.trans _ (code j hj)
  exact h.support.outside _ (fun b => a.code _ b j hj rfl)

theorem cleanup_step (a : Cleanup.Code base stop) (image : loaded u.mem base linkedBody)
    (live : u.ms = none) (site : u.rip = base + BitVec.ofNat 64 pc) (i : Slot)
    (atPC : offset i = pc) (ins : Instr) (code : instruction i = ins) :
    Segment base stop u [observe u ins] (step ins u) := by
  have addr : u.rip = pcAt base i := by rw [pcAt,atPC,site]
  rw [← code]
  exact actual_step live (addr ▸ a.away _) image _ addr

theorem free_steps (a : Cleanup.Code base stop) (image : loaded u.mem base linkedBody)
    (live : u.ms = none) (site : u.rip = base+927) (space : Cleanup.Scratch base p u.regs.rsp) :
    ∀ (_code : ∀ a, watch a → Binding.CodeApart a base linkedBody.length)
      (_sep : ImportSeparation watch base u.regs.rsp),
    ∃ xs, xs.length = 3 ∧ (∀ o ∈ xs, SafeAccess watch o) ∧ LinkedRun base stop u xs (beforeService freeImage (freeArgs u)) := by
  intro guard sep
  have push := cleanup_step (pc := 927) a image live site 192 (by decide +kernel)
    ⟨.push .q (.reg .rdi),1⟩ (by decide +kernel)
  rw [push_effect _ _ _ live] at push
  let w := (u.push .q u.regs.rdi).setRip (u.rip+1)
  have code : loaded w.mem base linkedBody :=
    fun i hi => (Cleanup.before_delta p u _ (space.text i hi)).trans (image i hi)
  have mid : w.rip = base+928 := by change u.rip+1 = _;rw [site,BitVec.add_assoc];rfl
  have move := cleanup_step (pc := 928) a code live mid 193 (by decide +kernel)
    ⟨.mov .q (.reg .rdi) (.reg .rax),3⟩ (by decide +kernel)
  rw [Cleanup.mov_ptr w live] at move
  have dest : w.rip+3 = u.rip+4 := by change u.rip+1+3 = _;rw [BitVec.add_assoc];rfl
  rw [dest] at move
  have atCall : (freeArgs u).rip = base+931 := by change u.rip+4 = _;rw [site,BitVec.add_assoc];rfl
  have call := cleanup_step (pc := 931) (u := freeArgs u) a code live atCall 194 (by decide +kernel)
    (importedCall freeImage) (by decide +kernel)
  refine ⟨_,rfl,?_,((push.append move).append call).block⟩
  intro o ho d hd
  simp only [List.mem_append,List.mem_singleton] at ho
  rcases ho with (rfl|rfl)|rfl
  · change Independent d ⟨u.rip,1,none,some (u.regs.rsp-8,8)⟩
    rw [site]
    exact independent_write ((guard _ hd).slice 927 1 (by decide +kernel))
      (sep.ordinary _ hd _ Cleanup.free_member).index
  · change Independent d ⟨w.rip,3,none,none⟩
    rw [mid]
    exact independent_fetch ((guard _ hd).slice 928 3 (by decide +kernel))
  · rw [invocation_access,atCall,if_neg (by decide +kernel)]
    change Independent d ⟨base+931,5,none,some (u.regs.rsp-8-8,8)⟩
    rw [BitVec.sub_sub]
    exact independent_write ((guard _ hd).slice 931 5 (by decide +kernel)) (sep.inner _ hd)

theorem free_lead (code : Cleanup.Code s.rip (continuation s))
    (e : Cleanup.Point s.rip exports u 927) (space : Cleanup.Scratch s.rip p u.regs.rsp)
    (h : LoadedAt s u exports l) (a : LoadArea watch s p) (stack : u.regs.rsp = sp s-8) :
    ∃ xs, xs.length = 3 ∧ (∀ o ∈ xs, SafeAccess watch o) ∧ LinkedRun s.rip (continuation s) (changeBytes l.writes u) xs
      (beforeService freeImage (freeArgs (changeBytes l.writes u))) :=
  free_steps code (h.image a e.image) (by rw [edited_state];exact e.live)
    (by rw [edited_state];exact e.site) (p := p) (by rw [edited_state];exact space)
    a.guardCode (by rw [edited_state]; exact stack.symm ▸ a.routes)

end Timer

end Discv5.ShellReceive.MacOS.X86_64

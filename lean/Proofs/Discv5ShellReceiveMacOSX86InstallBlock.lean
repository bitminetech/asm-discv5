import Proofs.Discv5ShellReceiveMacOSX86TimedEntry

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}


def beforeHead (s : Cpu) (m : Mem) (thread : Val) :=
  let saved := m.writeSize .q (sp s+200) thread
  let callback := saved.writeSize .q (sp s+176) (s.rip+916)
  let empty := callback.writeSize .q (sp s+208) 0
  empty.writeSize .q (sp s+184) (sp s+160)

def beforeLink (s : Cpu) (m : Mem) (thread : Val) :=
  let a := beforeHead s m thread
  a.writeSize .q (sp s+192) (a.readSize .q (thread+8))

def linked (s : Cpu) (m : Mem) (thread : Val) :=
  (beforeLink s m thread).writeSize .q (thread+8) (sp s+176)

theorem link_frame (s : Cpu) (m : Mem) (p : ProcessView) :
    Preserves s p m (linked s m p.thread) := by
  have t := (Preserves.refl s p m).localWrite 200 .q p.thread (by decide)
  have f := t.localWrite 176 .q (s.rip+916) (by decide)
  have b := f.localWrite 208 .q 0 (by decide)
  have a := b.localWrite 184 .q (sp s+160) (by decide)
  have old := a.localWrite 192 .q ((beforeHead s m p.thread).readSize .q (p.thread+8)) (by decide)
  exact old.write .q (sp s+176) fun _ h => h.head

theorem install_block (a : Layout s process) (h : At s exports u 110) :
    Block s.rip u installCleanup 26 := by
  have offsets : ∀ i : Fin installCleanup.length,
      offset ⟨26+i.val,by have : i.val < 10 := i.isLt;omega⟩ =
        ([110,118,125,133,145,153,161,165,173,181] : List Nat)[i.val]! := by decide +kernel
  have t := (Preserves.refl s process u.mem).localWrite 200 .q u.regs.rax (by decide)
  have f := t.localWrite 176 .q (s.rip+916) (by decide)
  have b := f.localWrite 208 .q 0 (by decide)
  have d := b.localWrite 184 .q (sp s+160) (by decide)
  have old := d.localWrite 192 .q ((beforeHead s u.mem u.regs.rax).readSize .q (u.regs.rax+8)) (by decide)
  have image {mem : Mem} (delta : Preserves s process u.mem mem) :=
    (h.stable.preserved a.protectedArea delta).image
  have full (x : Val) : Value.trunc .q x = x := BitVec.and_allOnes
  have pos : u.rip = s.rip + 110 := h.site
  have stack : u.regs.rsp = sp s := h.stack
  have each (i : Fin installCleanup.length) :
      let v := prefixState u installCleanup i.val
      v.ms = none ∧ loaded v.mem s.rip linkedBody ∧ v.rip =
        pcAt s.rip ⟨26+i.val,by have : i.val < 10 := i.isLt;omega⟩ := by
    dsimp only [pcAt]
    rw [offsets]
    rcases i with ⟨n, fit⟩
    change n < 10 at fit
    have slots : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases slots with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨h.live,h.stable.image,h.site⟩
    all_goals
      simp only [prefixState,installCleanup,List.take_succ_cons,List.take_zero,List.foldl_cons,
        List.foldl_nil,stack_register,h.live,callback_address,stack_immediate,head_load,stack_address,
        Regs.get,Regs.set,full]
      simp [pos,stack,BitVec.add_assoc]
    · exact image t
    · exact image t
    · exact image f
    · exact image b
    · exact image b
    · exact image d
    · exact image d
    · exact image old
    · exact image old
  exact ⟨by decide,by decide +kernel,fun i => (each i).1,fun i => (each i).2.1,fun i => (each i).2.2⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64

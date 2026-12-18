import Proofs.Discv5ShellOpenX86_64LinuxBind

namespace Discv5.ShellOpen.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Linux

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Operation → Val} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellReceive.X86_64.Linux (lea)
open Discv5.ShellEndpoint (Sockaddr)

def throughName (s : Cpu) (ep : UDPEndpoint) (c : Exchange) :=
  throughBind s ep c ++ [record s ep c .name]

def NameMemory (s u : Cpu) (c : Exchange) : Prop :=
  ∃ m, u.mem = applyWrites m (localBase s) (localBase s + 128) c.writes

theorem confinedName (e : Entry g ep s) (c : Exchange) (m : Mem) :
    Confined s m (applyWrites m (localBase s) (localBase s + 128) c.writes) := by
  let writes := c.writes.patch ⟨localBase s, localBase s + 128, 0⟩
  have area (item : Val × UInt8) (hit : item ∈ writes) : (workArea s).Contains item.1 := by
    obtain ⟨a, b⟩ := item
    obtain ⟨_, within⟩ := writesInside c ⟨localBase s, localBase s + 128, 0⟩ .name hit
    rcases within with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have ok := workspace e (off := 0) (width := 128) (by decide) i.val i.isLt
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at ok
      exact ok
    · exact workspace e (off := 128) (width := 4) (by decide) i.val i.isLt
  unfold applyWrites
  change Confined s m (writes.foldl _ m)
  clear_value writes
  induction writes generalizing m with
  | nil => exact fun _ _ => rfl
  | cons item rest ih =>
    rw [List.foldl_cons]
    refine Confined.trans ?_ (ih _ (fun i h => area i (List.mem_cons_of_mem _ h)))
    intro a away
    have ne : a ≠ item.1 := fun eq => away (eq.symm ▸ area item (by simp))
    exact Mem.read_write_ne _ _ _ _ ne

theorem nameCall (e : Entry g ep s) (p59 : Path ep s c flags t v 59 n log)
    (fd : t.regs.r13 = (allocated c.replies).fd) :
    ∃ z, Path ep s c flags z v 65 (n+6) (log ++ [record s ep c .name]) ∧
      z.regs.r13 = (allocated c.replies).fd ∧ z.regs.rax = returned c.replies .name ∧ NameMemory s z c := by
  obtain ⟨u, p60, regs, stored⟩ := p59.storeDword e 60 128 128 rfl
  have p61 := p60.move e 61 (.mov .q (.reg .rdi) (.reg .r13)) 3 .rdi _ rfl
    (moveRegister _ p60.work.live _ _ _)
  have p62 := p61.move e 62 (.mov .q (.reg .rsi) (.reg .rsp)) 3 .rsi _ rfl
    (moveRegister _ p61.work.live _ _ _)
  have p63 := p62.move e 63 (lea .rdx .rsp 128) 8 .rdx _ rfl
    (moveAddress _ p62.work.live _ _ _ _)
  have p64 := p63.move e 64 (.mov .d (.reg .rax) (.imm 51)) 5 .rax 51 rfl
    (moveImmediate _ p63.work.live _ _ _ rfl)
  have handle : u.regs.r13 = (allocated c.replies).fd := by rw [regs, fd]
  refine ⟨_, p64.trap e .name 65 ?_ ?_, handle, rfl, u.mem, ?_⟩
  · change Call.name 51 u.regs.r13 u.regs.rsp (u.regs.rsp + 128#64)
      ((u.mem.readSize .d (u.regs.rsp + 128#64)).truncate 32) = _
    rw [handle, p60.work.stack, stored]; rfl
  · change Confined s u.mem (applyWrites u.mem u.regs.rsp (u.regs.rsp + 128#64) c.writes)
    rw [p60.work.stack]
    exact confinedName e c _
  · change applyWrites u.mem u.regs.rsp (u.regs.rsp + 128#64) c.writes = _
    rw [p60.work.stack]; rfl

theorem nameProjection (bound : Bound ep s c flags) :
    (reference .linux ep c.replies).output =
      (inspectName .linux c.replies (allocated c.replies)).output ∧
    nativeTrace amd64 (scratch s) ep c = throughName s ep c ++
      (match c.replies.name with
       | .error _ => [record s ep c .close]
       | .ok _ => []) := by
  obtain ⟨out, log⟩ := configuredResult bound.1
  rw [out, log]
  cases reply : c.replies.name <;>
    simp only [throughName, throughBind, bindSocket, afterBind, bound.2.1, reply, issue,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, and_self]

end Discv5.ShellOpen.X86_64.Linux

import Proofs.Discv5ShellReceiveMacOSX86FirstChecked

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.ShellEndpoint.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Binding

variable {binder : Val} {edits : ByteEdits} {pending : Bool} {i : Image UInt8} {op : Service}

def Seventh (base stack : Val) (i : Image UInt8) (op : Service) :=
  op = .armQueue → ∀ j < 8, ∀ k < 8, stack+8+BitVec.ofNat 64 j ≠
    rebaseAddress base i.pointerSlot + BitVec.ofNat 64 k

theorem Seventh.outside (h : Seventh base s.regs.rsp i op) (queue : op = .armQueue) :
    ∀ j < 8, Outside base i s (s.regs.rsp+8 + BitVec.ofNat 64 j) := by
  have sep : ∀ a b : Fin 8, 8 + BitVec.ofNat 64 a.val ≠ -16 + BitVec.ofNat 64 b.val ∧
      8 + BitVec.ofNat 64 a.val ≠ -8 + BitVec.ofNat 64 b.val := by decide +kernel
  intro j hj
  have both := sep ⟨j,hj⟩
  refine ⟨h queue j hj,?_,?_⟩ <;> intro k hk eq
  all_goals simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_right_inj] at eq
  · exact (both ⟨k,hk⟩).1 eq
  · exact (both ⟨k,hk⟩).2 eq

theorem SlotMemory.dispatch
    (ready : Ready base (exports i.symbol) i s)
    (initial : SlotMemory base s.regs.rsp binder (exports i.symbol) i
      (changeBytes edits s).mem pending)
    (site : serviceAt i.callOffset = some op) (stop : Val)
    (seventh : pending = true → Seventh base s.regs.rsp i op)
    (safe : ∀ w ∈ edits, StackApart s.regs.rsp op w.1) :
    let start := changeBytes edits s
    let target := exports i.symbol
    let dest := arrival base target i start pending
    let trace := route base i start pending
    let writes := edits ++ bindingWrites base s.regs.rsp target i pending
    let calls := events i (s.regs.rsp-16) pending
    let logical := s.setRip target
    Run base stop binder exports start trace calls dest ∧
      dest.rip = exports op.symbol ∧ Arguments s dest op ∧
      SameBytes (overlay writes logical.mem) dest.mem ∧
      dest.mem.readSize .q (rebaseAddress base i.pointerSlot) = target ∧
      ∀ abi r, Run base stop binder exports start trace
        (calls ++ [.inl (.native op (request op logical) logical.regs.rsp (continuation logical)
          abi (replyWith writes r))]) (changeBytes writes (resume logical abi r)) := by
  have same : (changeBytes edits s).ms = s.ms ∧ (changeBytes edits s).rip = s.rip :=
    ByteEdits.preserve (P := fun u : Cpu => u.ms = s.ms ∧ u.rip = s.rip)
      ⟨rfl,rfl⟩ (fun _ prev _ _ => prev)
  have stack := (edited_arguments safe).stack
  obtain ⟨slot,link⟩ := initial.at_call (s := changeBytes edits s) ready same.1 same.2 stack
  have loans (lazy : pending = true) : StackLoans base i (changeBytes edits s) op := by
    refine ⟨link lazy,Seventh.outside ?_⟩
    rw [stack]
    exact seventh lazy
  obtain ⟨transfer,pc,args,ptr,call⟩ :=
    dispatch_edited (exports := exports) slot site stop loans ready.target safe
  have run := Transfer.run (exports := exports) transfer ready.image
    (fun lazy => (initial.mapping lazy).lazySlot)
  rw [args.stack] at run
  refine ⟨run,pc,args,arrival_overlay base _ i s edits pending,ptr,?_⟩
  intro abi r
  have stub := stub_arguments (exports i.symbol) s op
  rw [stub.args,stub.stack,stub.link,stub.reply,← resume_overlay]
  exact run.reply (call _ _)

end Binding

end Discv5.ShellReceive.MacOS.X86_64

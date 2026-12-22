import ImportedProofs.Secp256k1Sign.StepLoopLoanX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses)

open Crypto.Baseline (BorrowScope)
variable {scope : BorrowScope} {K L : Word → Prop} {u v y z : Cpu} {tr : Report}

def tailRows (stack : Word) : ReadRows :=
  some [] :: callRows stack ++ (some [] :: callRows stack) ++ [some []]

theorem TimerStage.stack_live {root actions : Word}
    (h : TimerStage l A base root actions i es s t) :
    t.regs.rsp = s.regs.rsp ∧ t.ms = none := by
  obtain ⟨jump,d,i',b,alloc,code,_,_,_,_,auth,c,permit,events,out,run,_,_,_,rfl⟩ := h
  have ret := (permit.env.complete.2 _ _ run).2.1.1
  exact ⟨by rw [ret.sp,jump.entry.stack]; bv_omega,ret.running⟩

theorem Committed.tail_rows (c : Committed L K l A base t v y z i es)
    (h : Survey P l A base s t i) :
    ∃ w, TimerStage l A base v.regs.rbx v.regs.r14 i es y w ∧
      WakeStage l A base v.regs.rbx v.regs.r14 i w z ∧
      (cursorData tailMove y ++ cursorData [branch l .timers] (placed y)) ++
        (cursorData tailMove w ++ cursorData [branch l .wakeup] (placed w)) ++
        cursorData successOps z = tailRows (s.regs.rsp - 72) := by
  obtain ⟨w,timer,wake⟩ := c.tail.order
  refine ⟨w,timer,wake,?_⟩
  obtain ⟨_,_,q⟩ := c.start
  obtain ⟨stack,live⟩ := timer.stack_live
  rw [tail_data,call_data,tail_data,call_data,success_data,placed_effect y c.events.live,
    placed_effect w live]
  change ([some []] : ReadRows) ++ callRows y.regs.rsp ++
    (([some []] : ReadRows) ++ callRows w.regs.rsp) ++ [some []] = _
  rw [stack,c.events.stack,q.stack,h.stack]
  rfl

theorem SurveyLoan.tail (h : SurveyLoan scope s i) :
    RowsLoan scope (tailRows (s.regs.rsp - 72)) := by
  simp [tailRows,callRows,RowsLoan,RowLoan,DataLoan]
  exact h.stack.at_address (k := 0) (by decide) (by bv_omega)

end Discv5.Step.X86_64

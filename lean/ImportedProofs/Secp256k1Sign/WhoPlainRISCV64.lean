import ImportedProofs.Secp256k1Sign.WhoPlain
import ImportedProofs.Secp256k1Sign.WhoIncludeRISCV64
import ImportedProofs.Secp256k1Sign.WhoMessageRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.SendMessage.RISCV64 (PrefixEffect)
open Discv5.MsgFinish.RISCV64 (layout)
open Discv5.PacketEncode.RISCV64 (ramView translation)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.RecordChange.RISCV64 (projection Projected copy_projection)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64

set_option maxRecDepth 42000
set_option maxHeartbeats 2200000

variable {s t u v : CPU} {i k : Input} {j : Nat} {l : LinkLayout}
    {p : Placement} {m n : RegisterMachine}

structure MessageCall (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (u : CPU) : Prop
    extends Sending s i j u where
  pc : u.pc = target l s.pc .message
  back : u.reg 1 = s.pc + 398
  ctx : u.reg 10 = i.layout.scratch.base
  addr : u.reg 11 = request i j

open private sender_regs from ImportedProofs.Secp256k1Sign.WhoSenderRISCV64

theorem Sending.message (h : Sending s i j v) (ip : v.pc = s.pc + 390) (l : LinkLayout) :
    let z := messageArgs.foldl (fun q op => op.step q) v
    let u := entryState l .message s.pc z
    z.pc = s.pc + 394 ∧ MessageCall l s i j u ∧ u.mem = v.mem := by
  obtain ⟨pc,mem,sp,work,slot,state,_,header,ch,a,b⟩ := prepare_message v
  dsimp only
  generalize messageArgs.foldl (fun q op => op.step q) v = z at *
  have pos : z.pc = s.pc + 394 := by rw [pc,ip,BitVec.add_assoc]; rfl
  obtain ⟨back,keep,x,y,w,r,q,p1,p2,_,_,_,p6⟩ := sender_regs l .message s.pc z
  refine ⟨pos,⟨⟨x.trans (sp.trans h.stack),y.trans (slot.trans h.slot),w.trans (state.trans h.state),
    q.trans (work.trans h.work),p6.trans (header.trans h.header),r.trans (ch.trans h.chosen)⟩,
    rfl,?_,p1.trans (a.trans h.work),p2.trans (b.trans h.slot)⟩,keep.trans mem⟩
  rw [back,pos,BitVec.add_assoc]
  rfl

variable {pt : Vector UInt8 33} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}
    {sig : ByteArray}

theorem Sending.skip_record (h : Sending s i j v) (data : Comparing i pt keys sig v.mem)
    (ip : v.pc = s.pc + (if older i then 370 else 390))
    (no : older i = false) :
    Sending s i j v ∧ v.pc = s.pc + 390 ∧ ForMessage i pt keys sig v.mem :=
  ⟨h,by simpa only [no,Bool.false_eq_true,if_false] using ip,data.skip no⟩

theorem RecordCopy.include_record {tr} {a : PartySpace}
    (h : RecordCopy l s i j u) (data : Comparing i pt keys sig v.mem)
    (valid : i.layout.Valid i.send) (input : i.Valid) (yes : older i = true)
    (prior : u.mem = markedRecord i v.mem)
    (view : VirtualState (translation p a.seen a.owned) m u)
    (visible : ∀ q, held i q → a.seen q)
    (unique : ∀ x, held i x → ∀ y, i.layout.scratch.Contains y → p.physical x = p.physical y → x = y)
    (entry : Copy.RISCV64.Entry (layout p) (target l s.pc .copyRecord) m)
    (run : Copy.RISCV64.Call (target l s.pc .copyRecord) m n tr) :
    let t := afterID p a u n
    Projected (translation p a.seen a.owned) p.ordinary m n u ∧
    Sending s i j t ∧ t.pc = s.pc + 390 ∧ ForMessage i pt keys sig t.mem := by
  have frame := copy_projection entry run view
  obtain ⟨active,ip,moved⟩ := h.leave view.regs frame.mapped.regs entry run
  refine ⟨frame,active,ip,data.include_record valid input yes moved unique ?_ ?_⟩
  · intro q hit
    rw [← prior]
    exact view.ram q (visible q hit)
  · exact fun q hit => (frame.mapped.ram q (visible q hit)).symm

theorem MessageCall.args (h : MessageCall l s i j u) (data : ForMessage i pt keys sig u.mem)
    (valid : i.layout.Valid i.send) (input : i.Valid) (w : waiting i = some j)
    {seen owned : Addr → Prop} (view : VirtualState (translation p seen owned) m u)
    (visible : ∀ q, held i q → seen q) :
    MessageArgs i j p m ∧ ForMessage i pt keys sig (ramView p m) := by
  have a : m.regs.get? .x10 = some (u.reg 10) := reg_eq (view.regs.gprs 10)
  have b : m.regs.get? .x11 = some (u.reg 11) := reg_eq (view.regs.gprs 11)
  have kept := data.keep (n := ramView p m) valid input (fun q hit => view.ram q (visible q hit))
  refine ⟨⟨kept.state.message valid input w,?_,?_⟩,kept⟩
  · simp only [RequestMessage.RISCV64.scratch,a,h.ctx,Option.getD_some]
  · simp only [RequestMessage.RISCV64.request,b,h.addr,Option.getD_some]

end Discv5.OnWhoareyou.RISCV64

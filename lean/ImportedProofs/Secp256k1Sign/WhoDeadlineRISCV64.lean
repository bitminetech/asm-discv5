import ImportedProofs.Secp256k1Sign.WhoDeadline
import ImportedProofs.Secp256k1Sign.WhoNonceCopyRISCV64
import ImportedProofs.Secp256k1Sign.WhoResendRISCV64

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

structure ResendCall (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (u : CPU) : Prop
    extends Sending s i j u where
  pc : u.pc = target l s.pc .resend
  back : u.reg 1 = s.pc + 510
  ctx : u.reg 10 = i.layout.scratch.base
  addr : u.reg 11 = request i j

open private sender_regs from ImportedProofs.Secp256k1Sign.WhoSenderRISCV64

theorem Sending.resend (h : Sending s i j v) (ip : v.pc = s.pc + 484) (l : LinkLayout) :
    let z := resendArgs.foldl (fun q op => op.step q) v
    let u := entryState l .resend s.pc z
    z.pc = s.pc + 506 ∧ ResendCall l s i j u ∧ u.mem = stamped i j v.mem := by
  obtain ⟨pc,mem,sp,work,slot,state,_,header,ch,a,b⟩ := prepare_resend v
  rw [h.slot,h.work] at mem
  dsimp only
  generalize resendArgs.foldl (fun q op => op.step q) v = z at *
  have pos : z.pc = s.pc + 506 := by rw [pc,ip,BitVec.add_assoc]; rfl
  obtain ⟨back,keep,x,y,w,r,q,p1,p2,_,_,_,p6⟩ := sender_regs l .resend s.pc z
  refine ⟨pos,⟨⟨x.trans (sp.trans h.stack),y.trans (slot.trans h.slot),w.trans (state.trans h.state),
    q.trans (work.trans h.work),p6.trans (header.trans h.header),r.trans (ch.trans h.chosen)⟩,
    rfl,?_,p1.trans (a.trans h.work),p2.trans (b.trans h.slot)⟩,keep.trans mem⟩
  rw [back,pos,BitVec.add_assoc]
  rfl

variable {idx : Fin 32} {out : PacketEncode.Output} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}
    {code : Crypto.Baseline.Address → Prop}

open private byte_agree word_agree from ImportedProofs.Secp256k1Sign.WhoSealedRISCV64

theorem NonceCopy.post {tr} {a : PartySpace} (h : NonceCopy l s i idx.val u)
    (g : RequestDispatch.Space i.layout i.send code)
    (input : i.Valid) (w : waiting i = some idx.val) (counts : RequestsResend.Counts i.layout i.mem)
    (data : Sealed i keys out (ramView p m))
    (queue : QueueResult i.mem (ramView p m) i.layout i.send out.wire)
    (view : VirtualState (translation p a.seen a.owned) m u)
    (stop : VirtualState (translation p a.seen a.owned) n v)
    (visible : ∀ q, held i q ∨ i.layout.actions.Contains q → a.seen q)
    (unique : ∀ x, Reply.footprint i.layout code x → ∀ y, i.layout.stateArea.Contains y →
      p.physical x = p.physical y → x = y)
    (entry : Copy.RISCV64.Entry (layout p) (target l s.pc .copyNonce) m)
    (run : Copy.RISCV64.Call (target l s.pc .copyNonce) m n tr) :
    let z := resendArgs.foldl (fun q op => op.step q) v
    let t := entryState l .resend s.pc z
    Projected (translation p a.seen a.owned) p.ordinary m n u ∧
    z.pc = s.pc + 506 ∧ ResendCall l s i idx.val t ∧ Posted i idx keys out (ramView p m) t.mem := by
  have frame := copy_projection entry run view
  obtain ⟨active,ip,moved⟩ := h.leave view.regs stop.regs entry run
  obtain ⟨pc,call,keep⟩ := active.resend ip l
  have copy := moved.nonce (i := i) (j := idx) (m := ramView p m) (n := ramView p n) g unique
  have posted := data.stamp g input w counts queue copy
  refine ⟨frame,pc,call,posted.keep g.valid input w counts ?_⟩
  intro q hit
  rw [keep]
  have room := g.valid.room
  have ctx := SendMessage.offset_within (off := 24) (n := 8) g.valid.scratch.1 (by omega) (by decide)
  have eq : (marked i idx.val v.mem).read64 (i.layout.scratch.base + 24) =
      (marked i idx.val (ramView p n)).read64 (i.layout.scratch.base + 24) := by
    apply PacketEncode.read64_agrees
    intro b hb
    have mem := Crypto.ARM64.Imported.caller_region_contains_offset _ ctx.1 b hb
    exact byte_agree (stop.ram _ (visible _ (.inl (.inr (ctx.2 _ mem))))).symm
  unfold stamped
  rw [eq]
  exact word_agree (byte_agree (stop.ram q (visible q hit)).symm)

end Discv5.OnWhoareyou.RISCV64

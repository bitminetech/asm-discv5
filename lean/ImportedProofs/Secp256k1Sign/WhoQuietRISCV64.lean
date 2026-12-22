import ImportedProofs.Secp256k1Sign.WhoAuthenticateRISCV64
import ImportedProofs.Secp256k1Sign.WhoQuiet
import ImportedProofs.Secp256k1Sign.WhoSampledRISCV64

namespace Discv5.OnWhoareyou.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.MsgFinish.RISCV64 (layout)
open Discv5.PacketEncode.RISCV64 (ramView translation)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.RecordChange.RISCV64 (projection Projected copy_projection)
set_option maxRecDepth 38000
set_option maxHeartbeats 2900000
variable {s t u v : CPU} {i k : Input} {j : Nat} {l : LinkLayout} {d : Party}
variable {a b : PartySpace}

theorem IdentityRun.actions {p : Placement} {m n : RegisterMachine} {a tr}
    (h : IdentityRun p a l s i j d u m n tr) (valid : i.layout.Valid i.send)
    (visible : ∀ q, i.layout.actions.Contains q → a.seen q)
    (unique : ∀ x, i.layout.actions.Contains x → ∀ y, (d.dst i).Contains y →
      p.physical x = p.physical y → x = y) :
    PacketEncode.SameBytes u.mem (afterID p a u n).mem i.layout.actions := by
  obtain ⟨dst,src,len,_,_⟩ := h.start.call.args h.start.view.regs
  have moved := copy_effect h.start.grant h.ran (n := 32) (by rw [len]; rfl)
  rw [dst,src,← Party.width i d] at moved
  have same := Copied.actions (m := ramView p m) (n := ramView p n) moved valid
    (Party.room h.start.loan d).1 unique
  refine ⟨valid.actions.1,?_⟩
  intro q seen
  exact (h.projected.mapped.ram q (visible q seen)).symm.trans
    ((same.2 q seen).trans (h.start.view.ram q (visible q seen)))

end Discv5.OnWhoareyou.RISCV64

namespace Discv5.OnWhoareyou.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.DeriveKeys.RISCV64 (buffers stack Completed)
open Discv5.SendMessage (Within)
set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
variable {s t u v : CPU} {i k : Input} {j : Nat} {l : LinkLayout} {pt : Vector UInt8 33}

theorem DeriveCall.actions (h : DeriveCall l s i j u) (a : Loan i j)
    (r : Completed u v) (valid : i.layout.Valid i.send) (sub : Within (DeriveKeys.RISCV64.stack u) i.layout.stack) :
    PacketEncode.SameBytes u.mem v.mem i.layout.actions := by
  have out := r.outcome
  rw [h.ptr] at out
  exact derive_actions valid sub a out

end Discv5.OnWhoareyou.RISCV64

namespace Discv5.OnWhoareyou.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Discv5.SendMessage (Within Changes)
open Discv5.IDSign.RISCV64 (Invocation)
set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
variable {s u v : CPU} {i : Input} {j : Nat} {l : LinkLayout} {pt : Vector UInt8 33}

theorem SigningCall.actions {layout} {c : Invocation layout} {env x trace steps out}
    (h : SigningCall l s i j pt c.cpu) (run : c.Scheduled env x trace steps out v)
    (valid : i.layout.Valid i.send) (sub : Within (IDSign.RISCV64.stack c.cpu) i.layout.stack)
    (seen : ∀ q, i.layout.actions.Contains q → c.layout.observed q) :
    PacketEncode.SameBytes c.cpu.mem v.mem i.layout.actions := by
  have r := run.1.post.2.2.2
  have output : IDSign.RISCV64.output c.cpu = signatureArea i := by
    rw [IDSign.RISCV64.output,h.args.output]
    rfl
  refine ⟨valid.actions.1,?_⟩
  intro p hp
  have away := outside_actions valid sub hp
  have off := signature_outside valid hp
  exact r.frame p (seen p hp) away (fun x => off (output ▸ x))

end Discv5.OnWhoareyou.RISCV64

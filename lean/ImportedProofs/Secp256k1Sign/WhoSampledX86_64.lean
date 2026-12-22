import ImportedProofs.Secp256k1Sign.WhoRetainX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read Event Environment)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.SendMessage (Within)
open Discv5.Init.X86_64.KeyCall (Entry CallResources Return budget)

set_option maxHeartbeats 2900000
set_option maxRecDepth 39000
attribute [local irreducible] keyContext publicKey ephemeral invokeSite

variable {s t u v x y : Cpu} {l : LinkLayout} {i k : Input} {j : Nat}
  {sha : Val} {d : UInt32} {g f auth owner : Authority} {a b : BorrowScope} {tr xs : List Event}

open PacketEncode (SameBytes)

theorem ScalarStart.actions {env tick} (h : ScalarStart a auth l s i j sha d g u)
    (run : Sampled a auth l s i j sha d g env tick u x y xs tr)
    (push : ∀ p, i.layout.actions.Contains p → ∀ b < 8, p ≠ s.regs.rsp - 64 + BitVec.ofNat 64 b)
    (keep : ∀ p, i.layout.actions.Contains p → a.protected p ∧ ¬auth.writable p) :
    SameBytes (byteView u.mem) (byteView (execute (block l (.test .key)) y).mem) i.layout.actions := by
  obtain ⟨draw,call,⟨e,eq,key⟩,_⟩ := run
  have first := draw_actions (site := .key) h.site.source h.site.dest h.grant draw.1 h.valid h.stack
  have second := call.actions key (by rw [eq]; exact keep) h.valid
  obtain ⟨_,_,_,_,mem,_⟩ := key_return l s.rip call.back h.exitIP key
  rw [mem]
  refine first.trans (PacketEncode.SameBytes.trans ?_ second)
  obtain ⟨active,pc⟩ := h.site.after draw.2.2.2
  have scratch := (loan h.valid h.w).scalar
  have off : ∀ n < 32, ∀ z < 8, i.layout.scratch.base + 13096 + BitVec.ofNat 64 n ≠
      s.regs.rsp - 64 + BitVec.ofNat 64 z :=
    fun n hn => h.clear _ (.inr (scratch.2 _ (caller_region_contains_offset _ scratch.1 n hn)))
  obtain ⟨_,pushed⟩ := active.point pc draw.2.1 off h.address
  refine ⟨h.valid.actions.1,?_⟩
  intro p seen
  rw [pushed,byteView_read,byteView_read,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact push p seen

end Discv5.OnWhoareyou.X86_64

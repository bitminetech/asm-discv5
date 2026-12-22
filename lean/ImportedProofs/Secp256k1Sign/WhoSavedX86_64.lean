import ImportedProofs.Secp256k1Sign.WhoCheckedX86_64
import ImportedProofs.Secp256k1Sign.WhoGuard
import ImportedProofs.Secp256k1Sign.WhoStopX86_64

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


open Crypto.HMACSHA256.X86_64 (savedBase)
open Discv5.Random.X86_64 (countState output)
open Discv5.RecordBuild.X86_64 (Saved)

variable {q : RequestFind.X86_64.Authority} {env : Environment a} {tick : Nat}
    {ts : List RequestFind.X86_64.Access}

structure SavedAccess (s : Cpu) (i : Input) (a : BorrowScope) (auth : Authority) : Prop where
  outside : ∀ b < 56, ¬held i (savedBase s + BitVec.ofNat 64 b)
  read : ∀ b < 56, a.protected (savedBase s + BitVec.ofNat 64 b) ∧
    ¬auth.writable (savedBase s + BitVec.ofNat 64 b)

theorem saved_push (m : Mem) (s : Cpu) (back : Val) (b : Nat) (hb : b < 56) :
    (m.writeSize .q (s.regs.rsp - 64) back).read (savedBase s + BitVec.ofNat 64 b) =
    m.read (savedBase s + BitVec.ofNat 64 b) := by
  rw [Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  intro k hk
  change s.regs.rsp - 48#64 + BitVec.ofNat 64 b ≠ s.regs.rsp - 64 + BitVec.ofNat 64 k
  change k < 8 at hk
  intro eq
  have value := congrArg BitVec.toNat eq
  simp [BitVec.toNat_add,BitVec.toNat_sub] at value
  omega

theorem ScalarStart.saved (h : ScalarStart a auth l s i j sha d g u)
    (run : Sampled a auth l s i j sha d g env tick u x y xs tr)
    (access : SavedAccess s i a auth) (saved : Saved s u) :
    Saved s (execute (block l (.test .key)) y) := by
  obtain ⟨draw,call,⟨e,eq,key⟩,_⟩ := run
  have keep := (_root_.X86_64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ h.grant draw.1).1
  have count : countState u = i.layout.cursor := by
    unfold countState
    rw [show u.regs.get .rdi = _ from h.site.source]
    rfl
  obtain ⟨_,_,_,_,mem,_⟩ := key_return l s.rip call.back h.exitIP key
  obtain ⟨active,pc⟩ := h.site.after draw.2.2.2
  have scratch := (loan h.valid h.w).scalar
  have off : ∀ n < 32, ∀ z < 8, i.layout.scratch.base + 13096 + BitVec.ofNat 64 n ≠
      s.regs.rsp - 64 + BitVec.ofNat 64 z :=
    fun n hn => h.clear _ (.inr (scratch.2 _ (caller_region_contains_offset _ scratch.1 n hn)))
  obtain ⟨_,pushed⟩ := active.point pc draw.2.1 off h.address
  intro b hb
  obtain ⟨read,free⟩ := access.read b hb
  rw [← eq] at free
  rw [mem,key.ran.readOnly _ read free,pushed,saved_push _ _ _ _ hb]
  obtain ⟨cursor,_,buf⟩ := outside_held h.valid (access.outside b hb)
  have st : ¬(Reseed.X86_64.privateStack u).Contains (savedBase s + BitVec.ofNat 64 b) := by
    rw [Reseed.X86_64.privateStack,show u.regs.get .rsp = _ from h.site.stack]
    have addr : savedBase s + BitVec.ofNat 64 b = s.regs.rsp - 64 + BitVec.ofNat 64 (16+b) := by
      change s.regs.rsp - 48#64 + _ = _
      rw [BitVec.ofNat_add]
      bv_omega
    rw [addr]
    exact below_saved (s.regs.rsp - 64) 664 (16+b) (by omega)
  rw [← count] at cursor
  have dest := buf .key
  rw [← h.site.dest] at dest
  exact (keep _ st cursor dest).trans (saved b hb)

theorem Checked.saved (h : Checked q a auth l s i j sha d g env tick t x y ts xs tr)
    (o : AnswerEntry q a auth l s i j sha d g) (access : SavedAccess s i a auth) :
    Saved s (execute (block l (.test .key)) y) := by
  have entry := (o.access _ _ h.arrived).1
  apply h.start.saved h.sampled access
  intro b hb
  rw [drawEntry,(h.arrived.gate.draw o.wait entry).2,saved_push _ _ _ _ hb]
  exact h.arrived.gate.saved b hb

end Discv5.OnWhoareyou.X86_64

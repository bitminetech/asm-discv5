import ImportedProofs.Secp256k1Sign.WhoMessageTextARM64
import ImportedProofs.Discv5SendMessage.ARM64EncoderPermissions

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self Allowed observation EventsSafe)
open Discv5.RecordChange.ARM64 (Protected protect linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {s t u v : State} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.ARM64.Access}

open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {idx : Fin 32} {pt : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}
    {code : Address → Prop}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey


def Located (l : LinkLayout) (s : State) (visits : Visits) :=
  ∀ w ∈ visits, w.2.pc = s.pc + BitVec.ofNat 64 (offset w.1) ∧ Installed l s.pc w.2

theorem Loaded.located {visits} (h : Loaded s visits) (start : Installed l s.pc s) :
    Located l s visits := fun w hit => ⟨(h w hit).1,(h w hit).2.installed start⟩

theorem Located.append {a b} (x : Located l s a) (y : Located l s b) : Located l s (a ++ b) := by
  intro w hit
  exact (List.mem_append.mp hit).elim (x w) (y w)

theorem Located.single {b : Block} (pc : t.pc = s.pc + BitVec.ofNat 64 (offset b))
    (image : Installed l s.pc t) : Located l s [(b,t)] := by
  intro w hit
  obtain rfl := List.mem_singleton.mp hit
  exact ⟨pc,image⟩

theorem Installed.via (h : Installed l s.pc t) (same : u.mem = t.mem) :
    Installed l s.pc u := by
  refine ⟨h.fit,h.aligned,?_,?_⟩ <;> rw [same]
  · exact h.loaded
  · exact h.executable

theorem Installed.frame (h : Installed l s.pc t)
    (read : ∀ q, textByte s q → u.mem.read8 q = t.mem.read8 q)
    (perm : ∀ q, textByte s q → u.mem.perm q = t.mem.perm q) : Installed l s.pc u := by
  have hit (k : Nat) (hk : k < (bytes l).length) : textByte s (s.pc + BitVec.ofNat 64 k) := by
    rw [show (bytes l).length = extent by cases l <;> rfl] at hk
    exact ⟨k,hk,rfl⟩
  refine ⟨h.fit,h.aligned,fun k hk => (read _ (hit k hk)).trans (h.loaded k hk),?_⟩
  apply (allPerm_true_iff _ (·.x) _ _).mpr
  intro k hk
  rw [perm _ (hit k hk)]
  exact (allPerm_true_iff _ (·.x) _ _).mp h.executable _ hk

theorem Installed.cells (h : Installed l s.pc t)
    (keep : ∀ q, textByte s q → u.mem.cells q = t.mem.cells q) : Installed l s.pc u := by
  apply h.frame (fun q hit => read8_of_cell _ (keep q hit))
  intro q hit
  unfold Memory.perm
  rw [keep q hit]

theorem EncodedPacket.located {P tr} (a : EncodedPacket l P s i idx pt keys sig code t tr v)
    (loan : ∀ q, textByte s q → code q) (text : Installed l s.pc t) :
    Located l s [(.test .encoded,v)] ∧ Installed l s.pc (afterEncoding l v) := by
  obtain ⟨peer,tick,run⟩ := a.execute
  have eq := _root_.ARM64.discv5_packet_encode.equal
  have restore := eq.abi _ _ _ _ _ _ peer tick t a.rights tr v run
  have ip : v.pc = s.pc + 492 := restore.1.trans a.start.call.back
  obtain ⟨_,_,effect⟩ := eq.reference _ _ _ _ _ _ peer tick t a.rights tr v run
  have result : Installed l s.pc v := text.frame
    (fun q hit => effect.shared q (.inl (.inl (loan q hit))))
    (fun q hit => run.text_permissions a.rights _root_.ARM64.discv5_copy.equal
      _root_.ARM64.discv5_store_be.equal q (.inl (loan q hit)))
  refine ⟨Located.single ip result,?_⟩
  rw [afterEncoding,encoded_check l v s.pc ip]
  exact result.via rfl

end Discv5.OnWhoareyou.ARM64

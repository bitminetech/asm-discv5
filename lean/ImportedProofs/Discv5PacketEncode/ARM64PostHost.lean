import ImportedProofs.Discv5PacketEncode.ARM64AfterSeal
import ImportedProofs.Discv5PacketEncode.ARM64CipherParent

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

variable {t : State} {q : Addr} {k : Nat}

private theorem held_range (rights : ReturnedRights (packetScope l f text).protected s t)
    (held : ∀ j < k, (packetScope l f text).protected (q + BitVec.ofNat 64 j))
    (test : Option Perm → Bool) :
    t.mem.allPerm test q k = s.mem.allPerm test q k ∧
    t.mem.allNoLazyFree q k = true := by
  induction k generalizing q with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have here : (packetScope l f text).protected q := by
      simpa only [BitVec.add_zero] using held 0 (by omega)
    have rest := ih (q := q+1#64) (by
      intro j hj
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact held (1+j) (by omega))
    simp only [Memory.allPerm,Memory.allNoLazyFree,rights.permissions q here,
      rights.materialized q here,rest.1,rest.2,Bool.not_false,Bool.and_true,and_self]

private theorem held_read (rights : ReturnedRights (packetScope l f text).protected s t)
    (held : ∀ j < k, (packetScope l f text).protected (q + BitVec.ofNat 64 j))
    (grant : s.mem.canRead q k = true) : t.mem.canRead q k = true := by
  rw [Memory.canRead,Bool.and_eq_true_iff] at grant ⊢
  exact ⟨(held_range rights held _).1.trans grant.1,(held_range rights held (fun _ => true)).2⟩

private theorem held_write (rights : ReturnedRights (packetScope l f text).protected s t)
    (held : (packetScope l f text).exclusive q)
    (grant : s.mem.canWrite q 1 = true) : t.mem.canWrite q 1 = true := by
  simpa only [Memory.canWrite,Memory.allPerm,rights.permissions q (.inr held)] using grant

private theorem single_read (rights : ReturnedRights (packetScope l f text).protected s t)
    (held : (packetScope l f text).protected q)
    (grant : s.mem.canRead q 1 = true) : t.mem.canRead q 1 = true := by
  refine held_read rights ?_ grant
  intro j hj
  have e : j = 0 := by omega
  simpa only [e,BitVec.add_zero] using held

theorem protected_word (host : HeaderHost base p l f text s)
    (word : OwnedWord l f q) : s.mem.canRead q 8 = true := by
  have reads (k : Nat) (b : Addr) (h : ∀ j < k, s.mem.canRead (b + BitVec.ofNat 64 j) 1 = true) :
      s.mem.canRead b k = true := by
    induction k generalizing b with
    | zero => rfl
    | succ k ih =>
      have head : s.mem.canRead b 1 = true := by
        simpa only [BitVec.add_zero] using h 0 (by omega)
      have rest := ih (b+1#64) (by
        intro j hj
        rw [BitVec.add_assoc,← BitVec.ofNat_add]
        exact h (1+j) (by omega))
      simp only [Memory.canRead,Memory.allPerm,Memory.allNoLazyFree,
        Bool.and_true,Bool.and_eq_true_iff] at head rest ⊢
      exact ⟨⟨head.1,rest.1⟩,head.2,rest.2⟩
  exact reads _ _ (fun j hj => host.site.rights.readable _ (.inr (word.owned j hj)))

private theorem cipher_instruction {code : Region} (frame : BodyFrame l f text s.mem t.mem)
    (rights : ReturnedRights (packetScope l f text).protected s t) (fit : code.Valid) (child : ∀ q, code.Contains q → text q)
    {k : Nat} (limit : 4 * k + 4 ≤ code.size) :
    let q := code.base + BitVec.ofNat 64 (4 * k)
    t.mem.canExec q 4 = s.mem.canExec q 4 ∧ t.mem.read32 q = s.mem.read32 q := by
  have read (j : Nat) (lt : j < 4) :
      t.mem.read8 (code.base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j) =
      s.mem.read8 (code.base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact frame.shared _ (.inl (child _ (offset_in fit (by omega))))
  have held (j : Nat) (lt : j < 4) :
      (packetScope l f text).protected
        (code.base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact .inl (.inl (child _ (offset_in fit (by omega))))
  refine ⟨(held_range rights held _).1,?_⟩
  simp only [Memory.read32]
  rw [read 0 (by decide),read 1 (by decide),read 2 (by decide),read 3 (by decide)]

theorem HeaderHost.after_cipher (w : Workspace l f i text) (host : HeaderHost base p l f text s) (rights : ReturnedRights (packetScope l f text).protected s t)
    (frame : BodyFrame l f text s.mem t.mem) : HeaderHost base p l f text t := by
  have raw : DataRights l f (fun q => t.mem.canRead q 1 = true) (fun q => t.mem.canWrite q 1 = true) := by
    refine ⟨fun q ok => single_read rights ?_ (host.site.rights.readable q ok),
      fun q ok => held_write rights ok (host.site.rights.writable q ok)⟩
    rcases ok with (bad | rest) | excl
    · exact bad.elim
    · exact .inl (.inr rest)
    · exact .inr excl
  have header (n : Nat) (hi : n + 8 ≤ 1064)
      (grant : s.mem.canRead (l.head + BitVec.ofNat 64 n) 8 = true) :
      t.mem.canRead (l.head + BitVec.ofNat 64 n) 8 = true := by
    refine held_read rights ?_ grant
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact .inr (w.clear_owned (by omega))
  have c := host.copy
  have r := host.sequence
  refine ⟨⟨host.site.valid,host.site.mapped,raw⟩,
    ⟨c.code,c.parent,?_,c.fit,c.child,c.separate,fun q ok => single_read rights (.inl (.inl ok)) (c.read q ok)⟩,
    ⟨r.code,r.parent,?_,r.fit,r.child,r.outside,fun q ok => held_write rights (.inr (.inl ok)) (r.write q ok)⟩,
    fun j ok => header j (by omega) (host.recordRead j ok),header 88 (by decide) host.sequenceRead,
    host.literal,host.mapped,?_⟩
  · intro k
    have word := cipher_instruction frame rights c.fit c.child (k := k.val)
      (by change 4*k.val+4 ≤ 48; omega)
    exact ⟨(c.image k).1,word.1.trans (c.image k).2.1,word.2.trans (c.image k).2.2⟩
  · intro k
    have word := cipher_instruction frame rights r.fit r.child (k := k.val)
      (by have bound : k.val < 7 := k.isLt; change 4*k.val+4 ≤ 28; omega)
    exact ⟨(r.image k).1,word.1.trans (r.image k).2.1,word.2.trans (r.image k).2.2⟩
  · intro j hj
    have inside := Crypto.ARM64.Imported.caller_region_contains_offset _ host.literal j hj
    exact (frame.shared _ (.inl (host.mapped _ inside))).trans (host.bytes j hj)

end Discv5.PacketEncode.ARM64

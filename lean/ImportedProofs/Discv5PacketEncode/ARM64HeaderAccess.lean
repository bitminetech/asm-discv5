import ImportedProofs.Discv5PacketEncode.ARM64HeaderHost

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

variable {j next : HeaderPoint} {xs ys : List UInt8}

variable {t : State} {m n : Memory}

theorem AccessKept.all (h : AccessKept m n) (test : Option Perm → Bool) (q : Addr) (k : Nat) :
    n.allPerm test q k = m.allPerm test q k := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => simp only [Memory.allPerm,h.perm,ih]

theorem AccessKept.read (h : AccessKept m n) {q : Addr} {k : Nat}
    (grant : m.canRead q k = true) : n.canRead q k = true := by
  rw [Memory.canRead,h.all]
  rw [Memory.canRead,Bool.and_eq_true_iff] at grant
  refine Bool.and_eq_true_iff.mpr ⟨grant.1,?_⟩
  have ready := grant.2
  clear grant
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    simp only [Memory.allNoLazyFree,Bool.and_eq_true_iff,Bool.not_eq_true'] at ready ⊢
    exact ⟨h.materialized q ready.1,ih ready.2⟩

theorem AccessKept.write (h : AccessKept m n) {q : Addr} {k : Nat}
    (grant : m.canWrite q k = true) : n.canWrite q k = true := by
  rw [Memory.canWrite,h.all]
  exact grant

theorem AccessKept.data (h : AccessKept m n)
    (grant : DataRights l f (fun q => m.canRead q 1 = true) (fun q => m.canWrite q 1 = true)) :
    DataRights l f (fun q => n.canRead q 1 = true) (fun q => n.canWrite q 1 = true) :=
  ⟨fun q valid => h.read (grant.readable q valid),fun q valid => h.write (grant.writable q valid)⟩

private theorem instruction_held {code : Region} (frame : BodyFrame l f text m n)
    (h : AccessKept m n) (fit : code.Valid) (child : ∀ q, code.Contains q → text q)
    {k : Nat} (limit : 4 * k + 4 ≤ code.size) :
    let q := code.base + BitVec.ofNat 64 (4 * k)
    n.canExec q 4 = m.canExec q 4 ∧ n.read32 q = m.read32 q := by
  have read (j : Nat) (lt : j < 4) :
      n.read8 (code.base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j) =
      m.read8 (code.base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact frame.shared _ (.inl (child _ (offset_in fit (by omega))))
  refine ⟨h.all _ _ _,?_⟩
  simp only [Memory.read32]
  rw [read 0 (by decide),read 1 (by decide),read 2 (by decide),read 3 (by decide)]

theorem HeaderHost.transport (host : HeaderHost base p l f text s) (ambient : Ambient s t)
    (frame : BodyFrame l f text s.mem t.mem) : HeaderHost base p l f text t := by
  have h := ambient.access
  have c := host.copy
  have r := host.sequence
  refine ⟨⟨host.site.valid,host.site.mapped,h.data host.site.rights⟩,
    ⟨c.code,c.parent,?_,c.fit,c.child,c.separate,fun q ok => h.read (c.read q ok)⟩,
    ⟨r.code,r.parent,?_,r.fit,r.child,r.outside,fun q ok => h.write (r.write q ok)⟩,
    fun j ok => h.read (host.recordRead j ok),h.read host.sequenceRead,
    host.literal,host.mapped,?_⟩
  · intro k
    have word := instruction_held frame h c.fit c.child (k := k.val)
      (by change 4*k.val+4 ≤ 48; omega)
    exact ⟨(c.image k).1,word.1.trans (c.image k).2.1,word.2.trans (c.image k).2.2⟩
  · intro k
    have word := instruction_held frame h r.fit r.child (k := k.val)
      (by have bound : k.val < 7 := k.isLt; change 4*k.val+4 ≤ 28; omega)
    exact ⟨(r.image k).1,word.1.trans (r.image k).2.1,word.2.trans (r.image k).2.2⟩
  · intro j hj
    have inside := Crypto.ARM64.Imported.caller_region_contains_offset _ host.literal j hj
    exact (frame.shared _ (.inl (host.mapped _ inside))).trans (host.bytes j hj)

end Discv5.PacketEncode.ARM64

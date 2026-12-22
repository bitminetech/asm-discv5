import ImportedProofs.Secp256k1Sign.DatagramEmptyCopyX86_64

namespace Discv5.OnDatagram.X86_64.Example

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (CtrRoutine literals)
open Crypto.Baseline (Region Authority)
open Discv5.Baseline (Address)

set_option maxHeartbeats 6200000
set_option maxRecDepth 56000

def entered := toEndpoint .linuxNode cpu

theorem installed : Resident entered.mem := by
  obtain ⟨_,_,_,_,_,_,_,_,mem,_⟩ := entry_shape .linuxNode cpu rfl (by decide +kernel)
  unfold entered
  rw [mem]
  intro q lo hi
  have away := off (q := q) (Or.inr (by omega))
  rw [store64_outside _ _ _ _ away.2,← frame_saved_memory .entry,
    frame_saved_outside .entry cpu _ away.1]
  exact placed q lo hi

theorem entry : Entry grants entered := by
  obtain ⟨pc,link,sp,_,_,dst,src,count,_,live⟩ := entry_shape .linuxNode cpu rfl (by decide +kernel)
  refine installed.entry (pc.trans (by decide +kernel)) live (by decide +kernel)
    (sp.trans (by decide +kernel)) ?_ ?_ ?_
  · unfold Copy.X86_64.continuation entered
    rw [link]
    decide +kernel
  · unfold entered
    rw [dst,count]
    decide +kernel
  · unfold entered
    rw [src,count]
    decide +kernel

theorem start : Start .linuxNode buffers input grants cpu := by
  refine ⟨valid,space,rfl,by decide +kernel,by decide +kernel,by decide +kernel,rfl,rfl,encoded,
    fun _ hit => off (.inl (source_low hit).1),?_,entry⟩
  intro q hit j eq
  have dist := (off (.inl (low hit))).2
  rw [eq,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at dist
  omega

variable {m : Mem} {p : Address}

theorem Resident.store (a : Resident m) (lo : p.toNat+8 ≤ 1048576) (v : Address) :
    Resident (m.writeSize .q p v) := by
  intro q h k
  rw [store64_outside]
  · exact a q h k
  · rw [BitVec.toNat_sub_of_le (by change p.toNat ≤ q.toNat;omega)]
    omega

theorem Resident.copy {s t : Cpu} {c : CopySite} {xs} (a : Resident s.mem)
    (e : MoveEntry c grants s) (h : Completed s t xs) (lo : c.dst.toNat+c.bytes ≤ 1048576) :
    Resident t.mem := by
  intro q high top
  refine Eq.trans ((e.result h).1.frame q ?_) (a q high top)
  intro j hj eq
  change q = c.dst + BitVec.ofNat 64 j at eq
  rw [eq,BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at high
  omega

end Discv5.OnDatagram.X86_64.Example

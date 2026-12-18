import ImportedProofs.Discv5SendMessage.X86_64Search

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open Discv5.SessionFind.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)

/-- The packet caller pushes six saved registers and reserves eight more
    bytes before CALL. Its child starts 64 bytes below entry RSP. -/
theorem packet_find_frame (v : l.Valid i) (a : l.isa = .x86_64)
    (ptr : s.regs.rsp = l.sp - 64#64) :
    64 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat % 16 = 8 ∧
    (∀ q, (SessionFind.X86_64.stack s).Contains q → l.stack.Contains q) ∧
    (returnSlot s).Valid ∧
    (∀ q, (returnSlot s).Contains q → l.stack.Contains q) ∧
    (SessionFind.X86_64.stack s).Disjoint (returnSlot s) := by
  have room := v.stackRoom
  have fit : 128 ≤ l.depth := by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,a]
  have aligned := v.stackAlign
  rw [Layout.linkBytes,a] at aligned
  change l.sp.toNat % 16 = 8 at aligned
  have top := l.sp.isLt
  have current : s.regs.rsp.toNat = l.sp.toNat - 64 := by
    rw [ptr]
    exact BitVec.toNat_sub_of_le (by change 64 ≤ l.sp.toNat; omega)
  have bottom : (s.regs.rsp - 64#64).toNat = s.regs.rsp.toNat - 64 :=
    BitVec.toNat_sub_of_le (by change 64 ≤ s.regs.rsp.toNat; omega)
  have low : l.stack.base.toNat = l.sp.toNat - l.depth := by
    change (l.sp - BitVec.ofNat 64 l.depth).toNat = _
    rw [BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    · rw [BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact room
  have extent : l.stack.bytes = l.depth + l.linkBytes := rfl
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩
  · intro q h
    change (s.regs.rsp-64#64).toNat ≤ q.toNat ∧ q.toNat < (s.regs.rsp-64#64).toNat + 64 at h
    change l.stack.base.toNat ≤ q.toNat ∧ q.toNat < l.stack.base.toNat + l.stack.bytes
    omega
  · change s.regs.rsp.toNat + 8 ≤ 2^64
    omega
  · intro q h
    change s.regs.rsp.toNat ≤ q.toNat ∧ q.toNat < s.regs.rsp.toNat + 8 at h
    change l.stack.base.toNat ≤ q.toNat ∧ q.toNat < l.stack.base.toNat + l.stack.bytes
    omega
  · intro q h ret
    change (s.regs.rsp-64#64).toNat ≤ q.toNat ∧ q.toNat < (s.regs.rsp-64#64).toNat + 64 at h
    change s.regs.rsp.toNat ≤ q.toNat ∧ q.toNat < s.regs.rsp.toNat + 8 at ret
    omega

theorem packet_find_entry {g} (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .x86_64)
    (running : s.ms = none) (ptr : s.regs.rsp = l.sp - 64#64)
    (args : FindArgs s l) (data : Lookup (byteView s.mem) l i)
    (df : s.flags.df = false) (host : FindHost l code g s) :
    SessionFind.X86_64.Entry g s := by
  obtain ⟨work,idReg,ep,root,tab,nv,ev,ni,ei,ci,ti⟩ := find_shape v data args
  obtain ⟨room,tableBound,_⟩ := lookup_areas v
  obtain ⟨lower,align,sub,valid,ret,apart⟩ := packet_find_frame v a ptr
  rw [← work] at room
  rw [← root] at tableBound
  refine ⟨running,host.callerImage,host.calleeImage,host.callerCodeValid,host.calleeCodeValid,
    host.calleeBelow,host.separateCode,lower,align,df,valid,room,nv,ev,
    tableBound,host.callerExecutable,host.calleeExecutable,?_,?_,?_,?_,?_,?_,?_,?_,
    host.returnCanonical,host.returnExecutable,host.returnSeparate⟩
  · exact fun q h => host.read q (.inr (.inr (.inl (ci q h))))
  · exact fun q h => host.read q (private_read (Layout.target_read v) q (ni q h))
  · exact fun q h => host.read q (private_read (Layout.endpoint_read v) q (ei q h))
  · exact fun q h => host.read q (.inr (.inl (ti q h)))
  · exact fun q h => host.read q (.inl (sub q h))
  · exact fun q h => host.write q (sub q h)
  · exact fun q h => host.read q (.inl (ret q h))
  · intro q h
    have st := sub q h
    refine ⟨fun r => (sep.text q (host.image q (.inl r))).1 st,
      fun r => (sep.text q (host.image q (.inr r))).1 st,
      fun r => v.stackScratch q ⟨st,ci q r⟩,
      fun r => stack_read_disjoint v (Layout.target_read v) q ⟨st,ni q r⟩,
      fun r => v.stackState q ⟨st,ti q r⟩,?_,
      fun r => stack_read_disjoint v (Layout.endpoint_read v) q ⟨st,ei q r⟩⟩
    exact apart q h

end Discv5.SendMessage.X86_64

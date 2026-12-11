import Proofs.Discv5NodeAddRISCV64WriteEffect

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

structure TailWrites (p : Placement) (s t u : Machine) (i : Nat) (enr : EthLib.Networking.Enr.Enr) : Prop where
  effects : ∃ id key endpoint seq len : Machine,
    let row := slotAddress (tableView p s) i
    BytePatch p t id (row + 0#64) 32 (fun j => (view p t).byteAt (enrBase s + BitVec.ofNat 64 j)) ∧
    BytePatch p id key (row + 32#64) 33 (fun j => (view p id).byteAt (enrBase s + 32#64 + BitVec.ofNat 64 j)) ∧
    BytePatch p key endpoint (row + 72#64) 32 (fun j => (view p key).byteAt ((endpointBuffer s).base + BitVec.ofNat 64 j)) ∧
    BytePatch p endpoint seq (row + 112#64) 8 (fun j => ((BitVec.ofNat 64 enr.seq.toNat) >>> (8*j)).setWidth 8) ∧
    BytePatch p seq len (row + 136#64) 8 (fun j => ((BitVec.ofNat 64 (recordLength p s)) >>> (8*j)).setWidth 8) ∧
    BytePatch p len u (row + 144#64) (recordLength p s)
      (fun j => (view p s).byteAt (payloadBase p s + BitVec.ofNat 64 j))

def tailWritesTrace (p : Placement) (s : Machine) (base : Address) (i : Nat) :
    List Discv5.Bucket.RISCV64.Access :=
  let slot := slotAddress (tableView p s) i
  fixedCopyTrace base .identifier slot (enrBase s) ++
    (fixedCopyTrace base .key slot (enrBase s + 32#64) ++
      (fixedCopyTrace base .endpoint slot (endpointBuffer s).base ++
        (sequenceStoreTrace base (enrBase s) slot ++
          (recordLengthStoreTrace base (recordBase s) slot ++
            recordPayloadTrace base slot (recordBase s) (payloadBase p s) (recordLength p s)))))

theorem tail_writes {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : Frame p s t) (fit : i < 442)
    (pc : t.regs.get? .PC = some (base + 248#64))
    (slot : t.regs.get? .x19 = some (slotAddress (tableView p s) i))
    (enrReg : t.regs.get? .x9 = some (enrBase s))
    (recordReg : t.regs.get? .x18 = some (recordBase s))
    (sp : t.regs.get? .x2 = some (localStack s).base) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length ≤ 2821 ∧ Frame p s u ∧
      u.regs.get? .PC = some (resumePC base 318) ∧
      u.regs.get? .x2 = some (localStack s).base ∧
      u.regs.get? .x19 = some (slotAddress (tableView p s) i) ∧ TailWrites p s t u i enr ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace = tailWritesTrace p s base i := by
  obtain ⟨id,_,one,l1,f1,pc1,idBytes,idOnly,idReg,idCert,idTrace⟩ :=
    copy_phase (phase := .identifier) entry ready fit pc slot enrReg sp
  obtain ⟨key,_,two,l2,f2,pc2,keyBytes,keyOnly,keyReg,keyCert,keyTrace⟩ :=
    copy_phase (phase := .key) entry f1 fit pc1
      ((idReg .x19 (by simp)).trans slot) ((idReg .x9 (by simp)).trans enrReg) ((idReg .x2 (by simp)).trans sp)
  obtain ⟨ep,_,three,l3,f3,pc3,epBytes,epOnly,epReg,epCert,epTrace⟩ :=
    copy_phase (phase := .endpoint) entry f2 fit pc2
      ((keyReg .x19 (by simp)).trans ((idReg .x19 (by simp)).trans slot))
      ((keyReg .x9 (by simp)).trans ((idReg .x9 (by simp)).trans enrReg))
      ((keyReg .x2 (by simp)).trans ((idReg .x2 (by simp)).trans sp))
  have epSlot := (epReg .x19 (by simp)).trans ((keyReg .x19 (by simp)).trans ((idReg .x19 (by simp)).trans slot))
  have epEnr := (epReg .x9 (by simp)).trans ((keyReg .x9 (by simp)).trans ((idReg .x9 (by simp)).trans enrReg))
  have epSP := (epReg .x2 (by simp)).trans ((keyReg .x2 (by simp)).trans ((idReg .x2 (by simp)).trans sp))
  have epRecord := (epReg .x18 (by simp)).trans ((keyReg .x18 (by simp)).trans ((idReg .x18 (by simp)).trans recordReg))
  obtain ⟨⟨_,⟨four,seqPeer⟩,l4,seqTrace⟩,f4,pc4,seqReg⟩ := sequence_store entry f3 fit epSP pc3 epSlot epEnr
  have seqSlot := (seqReg .x19 (by simp)).trans epSlot
  have seqRecord := (seqReg .x18 (by simp)).trans epRecord
  have seqSP := (seqReg .x2 (by simp)).trans epSP
  obtain ⟨⟨_,⟨five,lenPeer⟩,l5,lenTrace⟩,f5,pc5,length,lenReg⟩ := record_length_store entry f4 fit seqSP pc4 seqSlot seqRecord
  obtain ⟨u,_,six,l6,post,loc,data,outside,stack,selected,payloadCert,payloadTrace⟩ := payload_copy entry f5 fit pc5
    ((lenReg .x19 (by simp)).trans seqSlot) ((lenReg .x18 (by simp)).trans seqRecord)
    ((lenReg .x2 (by simp)).trans seqSP) length
  let seq := storedWord p base (⟨102,by decide⟩ : SiteIndex)
    (registerStep base (⟨101,by decide⟩ : SiteIndex) ep (.Regidx 5) (BitVec.ofNat 64 enr.seq.toNat))
    (slotAddress (tableView p s) i + 112#64) (BitVec.ofNat 64 enr.seq.toNat)
  refine ⟨u,_,one.append (two.append (three.append (four.replay.append (five.replay.append six)))),by simp only [List.length_append,l4,l5]; omega,post,loc,stack,selected,
    ⟨?_⟩,⟨idCert.1.append (keyCert.1.append (epCert.1.append (four.append (five.append payloadCert.1)))),
    idCert.2.append (keyCert.2.append (epCert.2.append (seqPeer.append (lenPeer.append payloadCert.2))))⟩,?_⟩
  · refine ⟨id,key,ep,seq,_,⟨idOnly,idBytes⟩,⟨keyOnly,keyBytes⟩,⟨epOnly,epBytes⟩,?_,?_,⟨outside,data⟩⟩
    · obtain ⟨grant,aligned⟩ := slot_write_word entry fit 112 (by decide) (by decide)
      obtain ⟨outside,value⟩ := stored_word_effect entry (t := registerStep base (⟨101,by decide⟩ : SiteIndex) ep (.Regidx 5)
        (BitVec.ofNat 64 enr.seq.toNat)) (⟨102,by decide⟩ : SiteIndex) (BitVec.ofNat 64 enr.seq.toNat) grant aligned
      exact ⟨fun a h => (outside a h).trans (congrArg (fun mem => mem[a]?) (register_memory _ _ _ _ _)),value⟩
    · obtain ⟨grant,aligned⟩ := slot_write_word entry fit 136 (by decide) (by decide)
      obtain ⟨outside,value⟩ := stored_word_effect entry (t := registerStep base (⟨103,by decide⟩ : SiteIndex) seq (.Regidx 12)
        (BitVec.ofNat 64 (recordLength p s))) (⟨104,by decide⟩ : SiteIndex)
        (BitVec.ofNat 64 (recordLength p s)) grant aligned
      exact ⟨fun a h => (outside a h).trans (congrArg (fun mem => mem[a]?) (register_memory _ _ _ _ _)),value⟩

  · rw [idTrace,keyTrace,epTrace,seqTrace,lenTrace,payloadTrace]
    rfl

theorem TailWrites.outside {p : Placement} {s t u : Machine} {i : Nat} {enr : EthLib.Networking.Enr.Enr}
    (bound : recordLength p s ≤ 300) (writes : TailWrites p s t u i enr) :
    WritesWithin p t u (slotAddress (tableView p s) i) 448 := by
  obtain ⟨id,key,ep,seq,len,ident,keyPatch,endpoint,sequence,length,payload⟩ := writes.effects
  intro physical denied
  have disjoint (off n : Nat) (fit : off + n ≤ 448) :
      ∀ j < n, physical ≠ (p.physical ((slotAddress (tableView p s) i + BitVec.ofNat 64 off) +
        BitVec.ofNat 64 j)).toNat := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact denied _ (by omega)
  exact (payload.1 _ (disjoint 144 _ (by omega))).trans ((length.1 _ (disjoint 136 8 (by decide))).trans
    ((sequence.1 _ (disjoint 112 8 (by decide))).trans ((endpoint.1 _ (disjoint 72 32 (by decide))).trans
      ((keyPatch.1 _ (disjoint 32 33 (by decide))).trans (ident.1 _ (disjoint 0 32 (by decide)))))))

theorem WritesWithin.saved {p : Placement} {s t u : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (fit : i < 442)
    (writes : WritesWithin p t u (slotAddress (tableView p s) i) 448) (saved : SavedImage p s t) : SavedImage p s u := by
  obtain ⟨valid,_,_,inside⟩ := slot_region entry fit
  intro k hk
  rw [← saved k hk]
  apply Discv5.SetEndpoint.RISCV64.mapped_bytes_congr
  intro j hj
  have spill := (spill_slot entry k hk).1 j hj
  exact writes.preserveByte entry
    (fun off offFit => slot_write_byte entry fit off offFit)
    (.inr ⟨stack s,by simp [writeRegions],spill⟩)
    (fun off offFit alias => (entry.stackApart (tableLoan p s) (by simp)) _ spill
      (inside _ (alias ▸ offset_in_region valid offFit)))

end Discv5.NodeAdd.RISCV64

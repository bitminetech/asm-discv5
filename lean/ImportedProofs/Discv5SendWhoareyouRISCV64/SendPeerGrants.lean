import ImportedProofs.Discv5SendWhoareyouRISCV64.SendPeerData

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinuxRAM
open Discv5.SendPacket.RISCV64
open Discv5.SetEndpoint.RISCV64 (decodeGPR read_gpr_known)

set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

theorem queue_patch_stable {p : Placement} {enter s : Machine}
    (stable : Stable p enter s) {peer : Address} (ordinary : p.ordinary peer) (byte : BitVec 8) :
    Stable p enter (patchRAM s peer byte) :=
  ⟨stable.1.trans ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, stable.2.trans (RAMFrame.insert ordinary byte)⟩

theorem byte_outside {p : Placement} {s : Machine} {a peer : Address} {byte : BitVec 8}
    (away : p.physical a ≠ peer) :
    (view p (patchRAM s peer byte)).byteAt a = (view p s).byteAt a := by
  change ((s.mem.insert peer.toNat byte)[(p.physical a).toNat]?).getD 0 =
    (s.mem[(p.physical a).toNat]?).getD 0
  have different : peer.toNat ≠ (p.physical a).toNat :=
    fun h => away (BitVec.eq_of_toNat_eq h.symm)
  rw [Std.ExtHashMap.getElem?_insert]
  simp [different]

set_option linter.unusedSimpArgs false in
theorem queue_load_word {p : Placement} {initial s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual initial base) (stable : Stable p initial s) (src : regidx)
    (origin : Address) (imm : BitVec 12) (known : decodeGPR s src = some origin)
    (width : ∀ i < 8, CanRead p initial (origin + imm.signExtend 64 + BitVec.ofNat 64 i))
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0) :
    let addr := origin + imm.signExtend 64
    (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) addr 8)) s := by
  let addr := origin + imm.signExtend 64
  have hit : CanRead p initial addr := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using width 0 (by decide)
  have ram := (entry.platform.readWord s stable addr width aligned).ordinary
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile s stable
  have user := (stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have low := Discv5.SetEndpoint.RISCV64.word_vmem_from_RAM status mode atStatus mprv user translation ram aligned
  have address : (get_transformed_data_addr src (imm.signExtend 64) (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr addr)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, read_gpr_known _ _ _ known,
      run_map, entry.platform.readAddress s stable addr hit, addr]
  simp only [EStateM.run] at address low
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map,
    EStateM.run, bind, EStateM.bind, pure, EStateM.pure, address, low, addr]

theorem queue_load_peer {p : Placement} {initial s t : Machine}
    {actual : Nat} {base peer origin : Address} {imm : BitVec 12} {src dst : regidx}
    (entry : Entry p actual initial base) (stable : Stable p initial s)
    (ordinary : p.ordinary peer) (outside : ∀ a, Protected p initial base a → p.physical a ≠ peer)
    (byte : BitVec 8) (known : decodeGPR s src = some origin)
    (width : ∀ i < 8, CanRead p initial (origin + imm.signExtend 64 + BitVec.ofNat 64 i))
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0)
    (effect : (execute_LOAD imm src dst false 8).run s = .ok (.Retire_Success ()) t) :
    (execute_LOAD imm src dst false 8).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  let addr := origin + imm.signExtend 64
  have old := queue_load_word entry stable src origin imm known width aligned
  have reg := (Discv5.SetEndpoint.RISCV64.decodeGPR_patch s src peer byte).trans known
  have shifted := queue_load_word entry (queue_patch_stable stable ordinary byte) src origin imm reg width aligned
  have same := Discv5.CandidateInsert.RISCV64.mappedBytes_congr_at
    (m := view p (patchRAM s peer byte)) (n := view p s) addr 8
    (fun i hi => byte_outside (outside _ (.inr (width i hi))))
  change (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run (patchRAM s peer byte) =
    .ok (.Ok (mappedBytes (view p (patchRAM s peer byte)) addr 8)) (patchRAM s peer byte) at shifted
  rw [same] at shifted
  exact load_word_peer (place := p) peer byte addr old shifted effect

theorem queue_store_peer {p : Placement} {initial s t : Machine}
    {actual : Nat} {base peer origin value : Address} {imm : BitVec 12} {src dst : regidx}
    (entry : Entry p actual initial base) (stable : Stable p initial s)
    (ordinary : p.ordinary peer) (outside : ∀ a, Protected p initial base a → p.physical a ≠ peer)
    (byte : BitVec 8) (source : decodeGPR s src = some value) (target : decodeGPR s dst = some origin)
    (width : ∀ i < 8, CanWrite p initial (origin + imm.signExtend 64 + BitVec.ofNat 64 i))
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0)
    (effect : (execute_STORE imm src dst 8).run s = .ok (.Retire_Success ()) t) :
    (execute_STORE imm src dst 8).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  let addr := origin + imm.signExtend 64
  have old := entry.platform.writeWord s stable addr width aligned
  have new := entry.platform.writeWord (patchRAM s peer byte) (queue_patch_stable stable ordinary byte)
    addr width aligned
  apply store_word_peer peer byte source target aligned old new ?_ effect
  intro i fit
  rw [← entry.platform.contiguous addr width aligned i fit]
  exact outside _ (.inr (.inr (width i fit)))

open Discv5.LogDistance.RISCV64 (Site)

structure QueueSiteGrant (p : Placement) (initial current : Machine) (base : Address) (site : Site) : Prop where
  load : ∀ imm src dst, site.scalar = .LOAD (imm, src, dst, false, 8) →
    ∃ origin, decodeGPR current src = some origin ∧
      (origin + imm.signExtend 64).toNat % 8 = 0 ∧
      (∀ i < 8, CanRead p initial (origin + imm.signExtend 64 + BitVec.ofNat 64 i))
  store : ∀ imm src dst, site.scalar = .STORE (imm, src, dst, 8) →
    ∃ origin value, decodeGPR current src = some value ∧ decodeGPR current dst = some origin ∧
      (origin + imm.signExtend 64).toNat % 8 = 0 ∧
      (∀ i < 8, CanWrite p initial (origin + imm.signExtend 64 + BitVec.ofNat 64 i))
  jump : ∀ imm dst, site.scalar = .JAL (imm, dst) →
    Sail.BitVec.access (base + BitVec.ofNat 64 site.offset + imm.signExtend 64) 0 = 0#1
  branch : ∀ imm a b kind, site.scalar = .BTYPE (imm, b, a, kind) →
    Sail.BitVec.access (base + BitVec.ofNat 64 site.offset + imm.signExtend 64) 0 = 0#1

theorem queue_fetch_loaded_peer {p : Placement} {s : Machine} {base peer : Address}
    (valid : (callerCode base).Valid) (loaded : Loaded (view p s) base)
    (outside : ∀ a, (callerCode base).Contains a → p.physical a ≠ peer) (byte : BitVec 8) :
    Loaded (view p (patchRAM s peer byte)) base := by
  intro i fit
  have bound : i + 1 ≤ 124 := by change i < 124 at fit; omega
  have hit := body_span valid (off := i) (width := 1) bound 0 (by decide)
  have inCode : (callerCode base).Contains (base + BitVec.ofNat 64 i) := by simpa using hit
  exact (byte_outside (outside _ inCode)).trans (loaded i fit)

theorem scalar_peer_effect {p : Placement} {initial s : Machine} {actual : Nat}
    {base code peer : Address} {site : Site}
    (entry : Entry p actual initial base) (safety : Stable p initial s)
    (inside : QueueScalar site.scalar)
    (atPC : s.regs.get? .PC = some (code + BitVec.ofNat 64 site.offset))
    (data : QueueSiteGrant p initial s code site)
    (ordinary : p.ordinary peer)
    (outside : ∀ a, Protected p initial base a → p.physical a ≠ peer) (byte : BitVec 8)
    (exec : Machine) (effect : (executeScalar site.scalar).run (put s .nextPC
      (code + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
      .ok (.Retire_Success ()) exec) :
    (executeScalar site.scalar).run (patchRAM (put s .nextPC
      (code + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) peer byte) =
      .ok (.Retire_Success ()) (patchRAM exec peer byte) := by
  let pc := code + BitVec.ofNat 64 site.offset
  let prep := put s .nextPC (pc + BitVec.ofNat 64 site.encoding.width)
  have stable : Stable p initial prep :=
    ⟨safety.1.trans ⟨fun other fixed =>
      read_put_other _ _ _ _ (fun eq => by subst other; contradiction),
      rfl, rfl, rfl, rfl⟩, safety.2⟩
  have patched := queue_patch_stable stable ordinary byte
  obtain ⟨zca, elp⟩ := entry.platform.profile prep stable.1
  obtain ⟨zca', elp'⟩ := entry.platform.profile _ patched.1
  have here : prep.regs.get? .PC = some pc := (read_put_other _ _ _ _ (by decide)).trans atPC
  have next : prep.regs.get? .nextPC = some (pc + BitVec.ofNat 64 site.encoding.width) :=
    read_put _ _ _
  apply queue_scalar_peer inside byte here next zca zca' elp elp'
    data.jump data.branch ?_ ?_ effect
  · intro imm src dst eq
    obtain ⟨origin, register, align, loan⟩ := data.load imm src dst eq
    have before : decodeGPR prep src = some origin := by
      rw [Discv5.SetEndpoint.RISCV64.decodeGPR_put_pc _ _ _]
      exact register
    have after := (Discv5.SetEndpoint.RISCV64.decodeGPR_patch prep src peer byte).trans before
    let addr := origin + imm.signExtend 64
    have first := queue_load_word entry stable src origin imm before loan align
    have second := queue_load_word entry patched src origin imm after loan align
    have same := Discv5.CandidateInsert.RISCV64.mappedBytes_congr_at
      (m := view p (patchRAM prep peer byte)) (n := view p prep) addr 8
      (fun i hi => byte_outside (outside _ (.inr (loan i hi))))
    simp only [addr] at same
    dsimp only at second
    rw [same] at second
    exact ⟨addr, p, first, second⟩
  · intro imm src dst eq
    obtain ⟨origin, value, source, target, aligned, loan⟩ := data.store imm src dst eq
    have srcReg : decodeGPR prep src = some value := by
      rw [Discv5.SetEndpoint.RISCV64.decodeGPR_put_pc _ _ _]
      exact source
    have dstReg : decodeGPR prep dst = some origin := by
      rw [Discv5.SetEndpoint.RISCV64.decodeGPR_put_pc _ _ _]
      exact target
    let addr := origin + imm.signExtend 64
    refine ⟨origin, p.physical addr, value, srcReg, dstReg, aligned,
      entry.platform.writeWord _ stable addr loan aligned,
      entry.platform.writeWord _ patched addr loan aligned, ?_⟩
    intro i fit
    rw [← entry.platform.contiguous addr loan aligned i fit]
    exact outside _ (.inr (.inr (loan i fit)))

set_option maxHeartbeats 5200000 in
theorem queue_body_retire_peer {p : Placement} {initial s t : Machine} {actual : Nat}
    {base peer : Address} {site : Site}
    (entry : Entry p actual initial base) (safety : Stable p initial s)
    (loaded : Loaded (view p s) base)
    (inside : site ∈ sites)
    (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (data : QueueSiteGrant p initial s base site)
    (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (ordinary : p.ordinary peer)
    (outside : ∀ a, Protected p initial base a → p.physical a ≠ peer) (byte : BitVec 8) :
    (LeanRV64D.Functions.fetch ()).run (patchRAM s peer byte) =
      .ok site.encoding.fetchResult (patchRAM s peer byte) ∧
    site.encoding.decode.run (patchRAM s peer byte) =
      .ok site.instr (patchRAM s peer byte) ∧
    (retireDecoded site.encoding.width site.instr).run (patchRAM s peer byte) =
      .ok true (patchRAM t peer byte) := by
  let shifted := patchRAM s peer byte
  have nextAt := scalar_peer_effect entry safety (queue_scalar_supported inside) atPC data ordinary outside byte
  have patchRetire := body_peer_retirement inside atPC retired byte nextAt
  have stable := queue_patch_stable safety ordinary byte
  obtain ⟨zca, elp⟩ := entry.platform.profile shifted stable.1
  have code := queue_fetch_loaded_peer entry.callerValid loaded
    (fun a h => outside a (.inl (.inl h))) byte
  have native := actual_fetch entry.callerValid entry.alignment code zca
    (fun a n width span => (entry.platform.fetch shifted stable a n width
      (fun i hi => .inl (span i hi))).ordinary) inside atPC
  exact ⟨native, decoded shifted zca elp inside, patchRetire⟩

end Discv5.SendWhoareyou.RISCV64

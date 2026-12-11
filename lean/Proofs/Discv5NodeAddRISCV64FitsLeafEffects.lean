import Proofs.Discv5NodeAddRISCV64FitsEdges

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)

private abbrev LeafSite := Discv5.LoadBE.RISCV64.Site

private def leafEncoding : Discv5.LoadBE.RISCV64.Encoding → Discv5.LogDistance.RISCV64.Encoding
  | .compressed w => .compressed w
  | .base w => .base w

@[simp] private theorem leafEncodingWidth (enc : Discv5.LoadBE.RISCV64.Encoding) :
    (leafEncoding enc).width = enc.width := by cases enc <;> rfl

private def leafSite (site : LeafSite) : Site :=
  ⟨site.offset,leafEncoding site.encoding,site.instr,site.scalar⟩

@[simp] private theorem leafWidth (site : LeafSite) : (leafSite site).encoding.width = site.encoding.width := by
  cases site with
  | mk offset encoding instr scalar => cases encoding <;> rfl
open Discv5.Bucket.RISCV64 (Placement Access)
open Discv5.SetEndpoint.RISCV64 (regNumber decodeGPR decodeGPR_put_pc aligned_add)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def LeavesKept (s t : Machine) : Prop :=
  t.mem = s.mem ∧ ∀ r : regidx, regNumber r ∈ [0,1,2,9,17,20,25,26] → decodeGPR t r = decodeGPR s r

theorem LeavesKept.trans {s t u : Machine} (a : LeavesKept s t) (b : LeavesKept t u) : LeavesKept s u :=
  ⟨b.1.trans a.1,fun r inList => (b.2 r inList).trans (a.2 r inList)⟩

private theorem leaf_effect {p : Placement} {initial s t : Machine} {base f : Address} {site : Site}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr)
    (frame : Frame p initial s) (pc : s.regs.get? .PC = some (f + BitVec.ofNat 64 site.offset))
    (supported : ScalarSupported site.scalar)
    (noStore : (match site.scalar with | .STORE _ => false | _ => true) = true)
    (loans : ScalarLoans p initial (put s .nextPC (f + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width))
      (f + BitVec.ofNat 64 site.offset) site.scalar)
    (actual : (retireScalar site.encoding.width (executeScalar site.scalar)).run s = .ok true t) :
    ∃ exec target, t = put exec .PC target ∧ exec.regs.get? .nextPC = some target ∧
      (executeScalar site.scalar).run (put s .nextPC (f + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) exec ∧
      FitsBodyEffect (put s .nextPC (f + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) exec site ∧
      FitsInstructionPC site (put s .nextPC (f + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width))
        exec (f + BitVec.ofNat 64 site.offset) (f + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width) := by
  obtain ⟨exec,target,executed,atTarget,done⟩ := successful_scalar_retirement pc actual
  have putFrame := frame.put .nextPC (f + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width) rfl
  have before := (read_put_other s .nextPC .PC
    (f + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width) (by decide)).trans pc
  exact ⟨exec,target,done,atTarget,executed,read_only_scalar_effect entry putFrame supported noStore before
    (read_put _ _ _) loans executed⟩

private theorem leaf_kept {s t exec : Machine} {fall target : Address} {site : Site}
    (effect : FitsBodyEffect (put s .nextPC fall) exec site) (done : t = put exec .PC target)
    (fixed : ∀ dst, scalarDestination site.scalar = some dst →
      regNumber dst = 0 ∨ regNumber dst ∉ [0,1,2,9,17,20,25,26]) : LeavesKept s t := by
  refine ⟨by rw [done]; exact effect.memory,?_⟩
  intro r live
  by_cases zero : regNumber r = 0
  · cases r with
    | Regidx n =>
      have n0 : n = 0 := BitVec.eq_of_toNat_eq zero
      subst n
      rfl
  rw [done,decodeGPR_put_PC,effect.unchanged r,decodeGPR_put_pc]
  intro dst written eq
  exact (fixed dst written).elim (fun z => zero (eq.trans z)) (fun h => h (eq ▸ live))

private theorem prefix_effect_class {site : LeafSite} (member : site ∈ Discv5.Model.PrefixEqual.RISCV64.sites) :
    ((match site.scalar with | .STORE _ => false | _ => true) = true) ∧
    (∀ dst, scalarDestination site.scalar = some dst →
      regNumber dst = 0 ∨ regNumber dst ∉ [0,1,2,9,17,20,25,26]) := by
  have checked : Discv5.Model.PrefixEqual.RISCV64.sites.all (fun i =>
      ((match i.scalar with | .STORE _ => false | _ => true) &&
        (scalarDestination i.scalar).all (fun d => regNumber d == 0 ||
          ![0,1,2,9,17,20,25,26].contains (regNumber d)))) = true := by decide +kernel
  have cls := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked site member)
  refine ⟨cls.1,?_⟩
  intro dst written
  have shape := cls.2
  rw [written] at shape
  simp only [Option.all_some, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at shape
  exact shape.elim Or.inl (fun missing => .inr (fun present => by
    have found := List.contains_iff_mem.mpr present
    rw [missing] at found
    contradiction))

private theorem lan_effect_class {site : LeafSite} (member : site ∈ Discv5.IPLAN.RISCV64.sites) :
    ((match site.scalar with | .STORE _ => false | _ => true) = true) ∧
    (∀ dst, scalarDestination site.scalar = some dst →
      regNumber dst = 0 ∨ regNumber dst ∉ [0,1,2,9,17,20,25,26]) := by
  have checked : Discv5.IPLAN.RISCV64.sites.all (fun i =>
      ((match i.scalar with | .STORE _ => false | _ => true) &&
        (scalarDestination i.scalar).all (fun d => regNumber d == 0 ||
          ![0,1,2,9,17,20,25,26].contains (regNumber d)))) = true := by decide +kernel
  have cls := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked site member)
  refine ⟨cls.1,?_⟩
  intro dst written
  have shape := cls.2
  rw [written] at shape
  simp only [Option.all_some, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at shape
  exact shape.elim Or.inl (fun missing => .inr (fun present => by
    have found := List.contains_iff_mem.mpr present
    rw [missing] at found
    contradiction))

theorem prefix_leaf_kept {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    {trace : List Discv5.Model.PrefixEqual.RISCV64.Observation}
    (ran : Discv5.Model.PrefixEqual.RISCV64.Replay (prefixCode base).base s trace t)
    (grants : ∀ e ∈ trace, EventGranted p initial base (prefixAccess e)) :
    LeavesKept s t ∧ ∀ e ∈ trace, WordEventAligned (prefixAccess e) := by
  induction ran with
  | done => exact ⟨⟨rfl,fun _ _ => rfl⟩,by simp⟩
  | @next before after final tail site member pc fetched decoded retired rest ih =>
    let f := (prefixCode base).base
    let addr := f + BitVec.ofNat 64 site.offset
    obtain ⟨supported,imm,even,_,_,_,scalar⟩ := prefix_site_facts member
    have baseAlign := prefix_alignment entry
    have pcEven : addr.toNat % 2 = 0 :=
      aligned_add (by decide) (show f.toNat % 2 = 0 from
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 2 ∣ 4) (Nat.dvd_of_mod_eq_zero baseAlign))) (by
        rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
        exact even)
    have jumps := jump_aligned addr _ pcEven imm
    have grant := grants _ List.mem_cons_self
    have loans := prefix_inputs member jumps grant
    have actual : (retireScalar site.encoding.width (executeScalar site.scalar)).run before = .ok true after := by
      simpa only [retireScalar,Discv5.Model.PrefixEqual.RISCV64.retireDecoded,scalar] using retired
    obtain ⟨noStore,fixed⟩ := prefix_effect_class member
    obtain ⟨exec,target,done,_,_,effect,_⟩ := leaf_effect (site := leafSite site) entry frame pc supported noStore (by simpa only [leafWidth,leafSite,leafEncodingWidth] using loans) (by simpa only [leafWidth,leafSite,leafEncodingWidth] using actual)
    have localKept := leaf_kept effect done fixed
    obtain ⟨post,_,_⟩ := prefix_peer_retirement entry frame member pc retired grant
    obtain ⟨tailKept,alignment⟩ := ih post (fun e listed => grants e (List.mem_cons_of_mem _ listed))
    refine ⟨localKept.trans tailKept,?_⟩
    intro e listed
    rcases List.mem_cons.mp listed with rfl | later
    · unfold WordEventAligned prefixAccess
      constructor
      · intro _ seen
        cases (Discv5.Model.PrefixEqual.RISCV64.observe f site before).data <;> simp at seen
      · intro _ seen
        cases seen
    · exact alignment e later

private def LANLive (s : Machine) (off : Nat) : Prop :=
  (off ≤ 2 → ((decodeGPR s (.Regidx 10)).getD 0).toNat % 8 = 0) ∧
  (2 < off → off ≤ 14 → ((decodeGPR s (.Regidx 12)).getD 0).toNat % 8 = 0)

private def LANEdge (site : LeafSite) (off : Nat) : Prop :=
  let next := site.offset + site.encoding.width
  match site.scalar with
  | .JAL (imm,_) => off = (BitVec.ofNat 64 site.offset + imm.signExtend 64).toNat
  | .BTYPE (imm,_,_,_) => off = next ∨ off = (BitVec.ofNat 64 site.offset + imm.signExtend 64).toNat
  | .JALR _ => False
  | _ => off = next

private theorem lan_edge {site : LeafSite} {s t : Machine} {f : Address}
    (flow : FitsInstructionPC (leafSite site) s t (f + BitVec.ofNat 64 site.offset)
      (f + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 (leafSite site).encoding.width))
    (direct : (match site.scalar with | .JALR _ => false | _ => true) = true) :
    ∃ next, LANEdge site next ∧ t.regs.get? .nextPC = some (f + BitVec.ofNat 64 next) := by
  have fall : f + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width =
      f + BitVec.ofNat 64 (site.offset + site.encoding.width) := by rw [BitVec.add_assoc,BitVec.ofNat_add]
  unfold FitsInstructionPC at flow
  simp only [leafSite,leafEncodingWidth] at flow
  unfold LANEdge
  cases op : site.scalar <;> rw [op] at flow direct <;> try contradiction
  case BTYPE data =>
    rcases data with ⟨imm,_,_,_⟩
    rcases flow with sequential | jump
    · exact ⟨_,.inl rfl,sequential.trans (congrArg some fall)⟩
    · refine ⟨_,.inr rfl,jump.trans (congrArg some ?_)⟩
      rw [BitVec.add_assoc,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  case JAL data =>
    rcases data with ⟨imm,_⟩
    refine ⟨_,rfl,flow.trans (congrArg some ?_)⟩
    rw [BitVec.add_assoc,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  all_goals exact ⟨_,rfl,flow.trans (congrArg some fall)⟩

private theorem lan_site_edge {site : LeafSite} (member : site ∈ Discv5.IPLAN.RISCV64.sites)
    {next : Nat} (edge : LANEdge site next) :
    next ≤ 170 ∧ site.offset < next ∧
    (next ≤ 2 → (scalarDestination site.scalar).all (fun d => regNumber d != 10) = true) ∧
    (2 < next → next ≤ 14 → (site.offset = 2 ∧ site.scalar = .ITYPE (16,.Regidx 10,.Regidx 12,.ADDI)) ∨
      (2 < site.offset ∧ (scalarDestination site.scalar).all (fun d => regNumber d != 12) = true)) := by
  simp only [Discv5.IPLAN.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    first | contradiction | (obtain rfl | rfl := edge) | (have h : next = _ := edge; subst next)
  all_goals
    refine ⟨by decide,by decide,?_ ,?_⟩
    · intro early
      first | decide | contradiction
    · intro afterSetup beforeReads
      first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨by decide,by decide⟩ | contradiction

private theorem lan_aligned {site : LeafSite} {s : Machine} (member : site ∈ Discv5.IPLAN.RISCV64.sites)
    (live : LANLive s site.offset) (base : Address) :
    WordEventAligned (lanAccess (Discv5.IPLAN.RISCV64.observe base site s)) := by
  constructor
  · intro a read
    simp only [Discv5.IPLAN.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> try contradiction
    all_goals
      first
      | change ((s.regs.get? .x10).map fun v => (v + 8#64,8)) = some (a,8) at read
        have aligned := live.1 (by decide)
        change ((s.regs.get? .x10).getD 0).toNat % 8 = 0 at aligned
        cases reg : s.regs.get? .x10 with
        | none => simp [reg] at read
        | some v =>
          rw [reg] at aligned
          have h : v + 8#64 = a := congrArg Prod.fst (Option.some.inj (by simpa only [reg,Option.map_some] using read))
          rw [← h]
          exact aligned_add (by decide) aligned (by decide)
      | change ((s.regs.get? .x12).map fun v => (v + _,8)) = some (a,8) at read
        have aligned := live.2 (by decide) (by decide)
        change ((s.regs.get? .x12).getD 0).toNat % 8 = 0 at aligned
        cases reg : s.regs.get? .x12 with
        | none => simp [reg] at read
        | some v =>
          rw [reg] at aligned
          have h := Option.some.inj (by simpa only [reg,Option.map_some] using read : some (_,8) = some (a,8))
          have addr : a = _ := (congrArg Prod.fst h).symm
          rw [addr]
          exact aligned_add (by decide) aligned (by decide)
      | change ((s.regs.get? .x12).map fun v => (v + _,1)) = some (a,8) at read
        cases reg : s.regs.get? .x12 <;> simp [reg] at read
  · intro _ seen
    cases seen

private theorem lan_leaf_path {p : Placement} {initial s t : Machine} {base stop : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    {trace : List Discv5.IPLAN.RISCV64.Observation}
    (ran : Discv5.IPLAN.RISCV64.Replay (lanCode base).base stop s trace t)
    (grants : ∀ e ∈ trace, EventGranted p initial base (lanAccess e))
    {link : Address} (lr : decodeGPR s (.Regidx 1) = some link)
    (returnPC : Sail.BitVec.update link 0 0#1 = stop)
    {off : Nat} (bound : off ≤ 170)
    (atPC : s.regs.get? .PC = some ((lanCode base).base + BitVec.ofNat 64 off))
    (live : LANLive s off) :
    LeavesKept s t ∧ ∀ e ∈ trace, WordEventAligned (lanAccess e) := by
  induction ran generalizing off with
  | done => exact ⟨⟨rfl,fun _ _ => rfl⟩,by simp⟩
  | @next before after final tail site member pc internal fetched decoded retired rest ih =>
    let f := (lanCode base).base
    let addr := f + BitVec.ofNat 64 site.offset
    obtain ⟨i,hi,index⟩ := List.mem_iff_getElem.mp member
    have size : site.offset < 172 := by
      rw [← index]
      exact Discv5.IPLAN.RISCV64.site_offset ⟨i,hi⟩
    have eq : site.offset = off := by
      have collision := Option.some.inj (pc.symm.trans atPC)
      have offset := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp collision)
      simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show site.offset < 2^64 by omega),
        Nat.mod_eq_of_lt (show off < 2^64 by omega)] using offset
    rw [← eq] at live
    obtain ⟨supported,imm,even,_,_,_,scalar⟩ := lan_site_facts member
    have baseAlign := lan_alignment entry
    have pcEven : addr.toNat % 2 = 0 :=
      aligned_add (by decide) (show f.toNat % 2 = 0 from
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 2 ∣ 4) (Nat.dvd_of_mod_eq_zero baseAlign))) (by
        rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
        exact even)
    have jumps := jump_aligned addr _ pcEven imm
    have aligned := lan_aligned member live f
    have grant := grants _ List.mem_cons_self
    have loans := lan_inputs member jumps grant aligned
    have actual : (retireScalar site.encoding.width (executeScalar site.scalar)).run before = .ok true after := by
      simpa only [retireScalar,Discv5.IPLAN.RISCV64.retireDecoded,scalar] using retired
    obtain ⟨noStore,fixed⟩ := lan_effect_class member
    obtain ⟨exec,target,done,atTarget,effect,effectState,flow⟩ := leaf_effect (site := leafSite site) entry frame pc supported noStore (by simpa only [leafWidth,leafSite,leafEncodingWidth] using loans) (by simpa only [leafWidth,leafSite,leafEncodingWidth] using actual)
    have kept := leaf_kept effectState done fixed
    obtain ⟨post,_,_⟩ := lan_peer_retirement entry frame member pc retired grant aligned internal
    have tailGrants (e : Discv5.IPLAN.RISCV64.Observation) (seen : e ∈ tail) :=
      grants e (List.mem_cons_of_mem _ seen)
    have retShape : site.scalar = .JALR (0,.Regidx 1,.Regidx 0) ∨
        (match site.scalar with | .JALR _ => false | _ => true) = true := by
      simp only [Discv5.IPLAN.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> first | exact .inr rfl | exact .inl rfl
    have atAfter : after.regs.get? .PC = some target := by rw [done]; exact read_put _ _ _
    have tailResult : LeavesKept after final ∧ ∀ e ∈ tail, WordEventAligned (lanAccess e) := by
      rcases retShape with isRet | direct
      · simp only [FitsInstructionPC,leafSite,isRet] at flow
        obtain ⟨value,oldLink,nextPC⟩ := flow
        rw [decodeGPR_put_pc,lr] at oldLink
        obtain rfl := Option.some.inj oldLink
        change exec.regs.get? .nextPC = some (Sail.BitVec.update (link + 0#64) 0 0#1) at nextPC
        rw [BitVec.add_zero,returnPC] at nextPC
        have stopAfter := atAfter.trans (atTarget.symm.trans nextPC)
        cases rest with
        | done => exact ⟨⟨rfl,fun _ _ => rfl⟩,by simp⟩
        | next _ _ _ away _ _ _ _ =>
          exact False.elim (away (by simp [Discv5.IPLAN.RISCV64.pc,stopAfter]))
      · obtain ⟨next,edge,nextPC⟩ := lan_edge flow direct
        obtain ⟨range,forward,track10,track12⟩ := lan_site_edge member edge
        have nextAt := atAfter.trans (atTarget.symm.trans nextPC)
        have transfer : LANLive after next := by
          constructor
          · intro early
            rw [done,decodeGPR_put_PC,effectState.unchanged _ (fun dst written => by
              have keep := track10 early
              change scalarDestination site.scalar = some dst at written
              rw [written] at keep
              exact (by simpa only [Option.all_some,bne_iff_ne] using keep : regNumber dst ≠ 10).symm),decodeGPR_put_pc]
            exact live.1 (by omega)
          · intro afterSetup beforeReads
            rcases track12 afterSetup beforeReads with ⟨here,setup⟩ | ⟨later,fixed⟩
            · rw [done,decodeGPR_put_PC]
              have aligned10 : ((decodeGPR (put before .nextPC
                  (f + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 (leafSite site).encoding.width))
                  (.Regidx 10)).getD 0).toNat % 8 = 0 := by
                rw [decodeGPR_put_pc]
                exact live.1 (by omega)
              change (executeScalar site.scalar).run _ = _ at effect
              rw [setup] at effect
              exact decodeGPR_after_addi aligned10 (by decide) effect
            · rw [done,decodeGPR_put_PC,effectState.unchanged _ (fun dst written => by
                change scalarDestination site.scalar = some dst at written
                rw [written] at fixed
                exact (by simpa only [Option.all_some,bne_iff_ne] using fixed : regNumber dst ≠ 12).symm),decodeGPR_put_pc]
              exact live.2 later (by omega)
        exact ih post tailGrants ((kept.2 (.Regidx 1) (by decide)).trans lr) range nextAt transfer
    refine ⟨kept.trans tailResult.1,?_⟩
    intro e seen
    rcases List.mem_cons.mp seen with rfl | later
    · exact aligned
    · exact tailResult.2 e later

theorem lan_leaf_kept {p : Placement} {initial s t : Machine} {base stop : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    {trace : List Discv5.IPLAN.RISCV64.Observation}
    (ran : Discv5.IPLAN.RISCV64.Replay (lanCode base).base stop s trace t)
    (grants : ∀ e ∈ trace, EventGranted p initial base (lanAccess e))
    (pointer : ((decodeGPR s (.Regidx 10)).getD 0).toNat % 8 = 0)
    {link : Address} (lr : decodeGPR s (.Regidx 1) = some link)
    (returnPC : Sail.BitVec.update link 0 0#1 = stop)
    (first : s.regs.get? .PC = some (lanCode base).base) :
    LeavesKept s t ∧ ∀ e ∈ trace, WordEventAligned (lanAccess e) := by
  have atEntry : s.regs.get? .PC = some ((lanCode base).base + BitVec.ofNat 64 0) := by simpa using first
  exact lan_leaf_path entry frame ran grants lr returnPC (off := 0) (by decide) atEntry
    ⟨fun _ => pointer,fun absurd => by omega⟩

end Discv5.NodeAdd.RISCV64

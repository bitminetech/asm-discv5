import Proofs.Discv5ENREndpointX86_64Control
import Proofs.Discv5ENREndpoint

namespace Discv5.ENREndpoint.X86_64

open X86

set_option Elab.async false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def clearOutput (s : Cpu) : Mem :=
  (((s.mem.writeN (destination s) 0 8).writeN (destination s + 8#64) 0 8).writeN
    (destination s + 16#64) 0 8).writeN (destination s + 24#64) 0 8

def finishIPv4 (s : Cpu) : Mem :=
  let v := fields s.mem (source s)
  (((clearOutput s).writeN (destination s) v.port4 8).writeN (destination s + 8#64) 4 8).writeN
    (destination s + 16#64) (v.ip4.zeroExtend 64) 4

def finishIPv6 (s : Cpu) : Mem :=
  let v := fields s.mem (source s)
  ((((clearOutput s).writeN (destination s) (selectedPort6 v) 8).writeN (destination s + 8#64) 6 8).writeN
    (destination s + 16#64) v.ip6Low 8).writeN (destination s + 24#64) v.ip6High 8

private theorem start {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∃ t, Segment s s t [0,1,2,3,4,5] ∧ Stable s t ∧ t.rip = sitePC s.rip 6 ∧
      t.mem = clearOutput s ∧ t.regs.rcx = (fields s.mem (source s)).presence ∧ t.regs.rax = 0 := by
  have first : s.rip = sitePC s.rip 0 := by
    change s.rip = s.rip + 0#64
    exact (BitVec.add_zero _).symm
  obtain ⟨h0, k0, p0, z0⟩ := xorAt entry (Stable.refl s) 0 1 rfl first rfl
  obtain ⟨h1, k1, p1⟩ := storeAt entry k0 1 2 0 3 .q .rax 0 rfl p0
    (nextSite s.rip 1 2 3 rfl) (by simp [Cpu.getReg, Regs.get, z0]) (by decide)
  obtain ⟨h2, k2, p2⟩ := storeAt entry k1 2 3 8 4 .q .rax 0 rfl p1
    (nextSite s.rip 2 3 4 rfl) (by simp [memoryUpdate, xorState, Cpu.getReg, Regs.get, Regs.set]) (by decide)
  obtain ⟨h3, k3, p3⟩ := storeAt entry k2 3 4 16 4 .q .rax 0 rfl p2
    (nextSite s.rip 3 4 4 rfl) (by simp [memoryUpdate, xorState, Cpu.getReg, Regs.get, Regs.set]) (by decide)
  obtain ⟨h4, k4, p4⟩ := storeAt entry k3 4 5 24 4 .q .rax 0 rfl p3
    (nextSite s.rip 4 5 4 rfl) (by simp [memoryUpdate, xorState, Cpu.getReg, Regs.get, Regs.set]) (by decide)
  obtain ⟨h5, k5, p5⟩ := loadAt entry k4 5 6 120 4 .q .rcx
    (fields s.mem (source s)).presence rfl p4 (nextSite s.rip 5 6 4 rfl)
    (Or.inr (Or.inl rfl)) (by decide) (by decide) (by rw [Value.writeView_q]; rfl)
  exact ⟨_, (((h0.append h1).append h2).append h3).append (h4.append h5), k5, p5,
    by simp [writeRegPC, memoryUpdate, clearOutput, xorState], rfl, rfl⟩

structure Finished (s t : Cpu) (mem : Mem) (status : Val) : Prop where
  pc : t.rip = continuation s
  live : t.ms = none
  kept : kept t = kept s
  stack : t.regs.rsp = s.regs.rsp + 8#64
  frame : Frame s t.mem
  memory : t.mem = mem
  result : t.regs.rax = status

private theorem finished {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t)
    {mem : Mem} {status : Val} (memory : t.mem = mem) (value : t.regs.rax = status) :
    Finished s (returned s t) mem status :=
  ⟨rfl, stable.running entry, stable.kept, rfl, stable.frame, memory, value⟩

private theorem success4 {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t)
    (pc : t.rip = sitePC s.rip 13) (memory : t.mem = clearOutput s)
    (port : t.regs.rdx = (fields s.mem (source s)).port4) :
    ∃ u, Segment s t u [13,14,15,16,17,18] ∧ Finished s u (finishIPv4 s) 1 := by
  let f := fields s.mem (source s)
  obtain ⟨h13, k13, p13⟩ := storeAt entry stable 13 14 0 3 .q .rdx f.port4 rfl pc
    (nextSite s.rip 13 14 3 rfl) (by simpa [Cpu.getReg, Regs.get] using port) (by decide)
  obtain ⟨h14, k14, p14⟩ := storeImmAt entry k13 14 15 8 8 4 rfl p13
    (nextSite s.rip 14 15 8 rfl) (by decide)
  obtain ⟨h15, k15, p15⟩ := loadAt entry k14 15 16 80 3 .d .rdx (f.ip4.zeroExtend 64) rfl p14
    (nextSite s.rip 15 16 3 rfl) (Or.inr (Or.inr rfl)) (by decide) (by decide) (by simp [f, fields, Mem.readSize, Value.writeView, Discv5.IPLAN.X86_64.low32])
  obtain ⟨h16, k16, p16⟩ := storeAt entry k15 16 17 16 3 .d .rdx (f.ip4.zeroExtend 64) rfl p15
    (nextSite s.rip 16 17 3 rfl) (by
      simp [writeRegPC, Cpu.getReg, Regs.get, Regs.set, Discv5.IPLAN.X86_64.low32]) (by decide)
  obtain ⟨h17, k17, p17⟩ := successAt entry k16 17 18 rfl p16 rfl
  have h18 := retAt entry k17 18 rfl p17
  exact ⟨_, ((((h13.append h14).append h15).append h16).append h17).append h18,
    finished entry k17 (by simp [memoryUpdate, writeRegPC, memory, f, finishIPv4]) rfl⟩

private theorem success6 {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t)
    (pc : t.rip = sitePC s.rip 30) (memory : t.mem = clearOutput s)
    (port : t.regs.rdx = selectedPort6 (fields s.mem (source s))) :
    ∃ u, Segment s t u [30,31,32,33,34,35,36,37] ∧ Finished s u (finishIPv6 s) 1 := by
  let f := fields s.mem (source s)
  obtain ⟨h26, k26, p26⟩ := storeAt entry stable 30 31 0 3 .q .rdx (selectedPort6 f) rfl pc
    (nextSite s.rip 30 31 3 rfl) (by simpa [Cpu.getReg, Regs.get] using port) (by decide)
  obtain ⟨h27, k27, p27⟩ := storeImmAt entry k26 31 32 8 8 6 rfl p26
    (nextSite s.rip 31 32 8 rfl) (by decide)
  obtain ⟨h28, k28, p28⟩ := loadAt entry k27 32 33 96 4 .q .rdx f.ip6Low rfl p27
    (nextSite s.rip 32 33 4 rfl) (Or.inr (Or.inr rfl)) (by decide) (by decide) (by rw [Value.writeView_q]; rfl)
  obtain ⟨h29, k29, p29⟩ := storeAt entry k28 33 34 16 4 .q .rdx f.ip6Low rfl p28
    (nextSite s.rip 33 34 4 rfl) (by simp [writeRegPC, Cpu.getReg, Regs.get, Regs.set]) (by decide)
  obtain ⟨h30, k30, p30⟩ := loadAt entry k29 34 35 104 4 .q .rdx f.ip6High rfl p29
    (nextSite s.rip 34 35 4 rfl) (Or.inr (Or.inr rfl)) (by decide) (by decide) (by rw [Value.writeView_q]; rfl)
  obtain ⟨h31, k31, p31⟩ := storeAt entry k30 35 36 24 4 .q .rdx f.ip6High rfl p30
    (nextSite s.rip 35 36 4 rfl) (by simp [writeRegPC, Cpu.getReg, Regs.get, Regs.set]) (by decide)
  obtain ⟨h32, k32, p32⟩ := successAt entry k31 36 37 rfl p31 rfl
  have h33 := retAt entry k32 37 rfl p32
  exact ⟨_, (((((h26.append h27).append h28).append h29).append h30).append h31).append (h32.append h33),
    finished entry k32 (by simp [memoryUpdate, writeRegPC, memory, f, finishIPv6]) rfl⟩

private theorem reject {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t)
    (pc : t.rip = sitePC s.rip 38) (memory : t.mem = clearOutput s) (zero : t.regs.rax = 0) :
    ∃ u, Segment s t u reject6 ∧ Finished s u (clearOutput s) 0 :=
  ⟨_, retAt entry stable 38 rfl pc, finished entry stable memory zero⟩

private theorem finishSelected {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t)
    (pc : t.rip = sitePC s.rip 28) (memory : t.mem = clearOutput s)
    (zero : t.regs.rax = 0) (port : t.regs.rdx = selectedPort6 (fields s.mem (source s))) :
    ∃ u, Segment s t u (portTail (selectedPort6 (fields s.mem (source s)))) ∧
      if selectedPort6 (fields s.mem (source s)) = 0#64 then Finished s u (clearOutput s) 0
      else Finished s u (finishIPv6 s) 1 := by
  obtain ⟨h28, k28, p28, z28⟩ := testAt entry stable 28 29 rfl pc rfl
  by_cases noPort : selectedPort6 (fields s.mem (source s)) = 0#64
  · obtain ⟨h29, k29, p29⟩ := jumpAt entry k28 29 38 2 33 .e true rfl p28
      (z28.trans (by rw [port, noPort]; rfl)) rfl
    obtain ⟨u, done, outcome⟩ := reject entry k29 p29 memory zero
    exact ⟨u, by simpa [portTail, noPort] using (h28.append h29).append done,
      by simpa [noPort] using outcome⟩
  · obtain ⟨h29, k29, p29⟩ := jumpAt entry k28 29 30 2 33 .e false rfl p28
      (z28.trans (by simp [port, noPort])) rfl
    obtain ⟨u, done, outcome⟩ := success6 entry k29 p29 memory port
    exact ⟨u, by simpa [portTail, noPort] using (h28.append h29).append done,
      by simpa [noPort] using outcome⟩

private theorem testFlag (flags : Val) (bit : Fin 4) :
    (Value.trunc .b (flags &&& (BitVec.ofNat 4 (2^bit.val)).zeroExtend 64) == 0#64) =
      !flags.getLsbD bit.val := by
  rw [Discv5.ENREndpoint.low_mask]
  have trunc (a : BitVec 4) : Value.trunc .b (a.zeroExtend 64) = a.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k bound
    simp only [Value.trunc, BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, bound,
      decide_true, Bool.true_and]
    by_cases small : k < 4
    · have fit : k < 8 := by omega
      simp [BitVec.getLsbD_allOnes, fit]
    · simp [BitVec.getLsbD_of_ge a k (by omega)]
  rw [trunc, show 0#64 = (0#4).zeroExtend 64 by rfl, Discv5.ENREndpoint.zeroExtend_eq]
  have bits : ∀ (f : BitVec 4) (b : Fin 4),
      (f &&& BitVec.ofNat 4 (2^b.val) == 0#4) = !f.getLsbD b.val := by decide +kernel
  simpa [BitVec.getLsbD_setWidth, bit.isLt] using bits (flags.setWidth 4) bit

private theorem path6 {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t)
    (pc : t.rip = sitePC s.rip 19) (memory : t.mem = clearOutput s)
    (presence : t.regs.rcx = (fields s.mem (source s)).presence) (zero : t.regs.rax = 0) :
    ∃ u, Segment s t u (tail6 (fields s.mem (source s))) ∧
      if accepts6 (fields s.mem (source s)) then Finished s u (finishIPv6 s) 1
      else Finished s u (clearOutput s) 0 := by
  let f := fields s.mem (source s)
  change ∃ u, Segment s t u (tail6 f) ∧
    if accepts6 f then Finished s u (finishIPv6 s) 1 else Finished s u (clearOutput s) 0
  obtain ⟨h19, k19, p19, z19⟩ := testPresenceAt entry stable 19 20 4 rfl pc rfl
  have flag2 : (testPresenceState t 4 (sitePC s.rip 20)).flags.zf = !route6 f :=
    z19.trans ((congrArg (fun v => Value.trunc .b (v &&& 4#64) == 0#64) presence).trans
      (testFlag f.presence 2))
  cases ipv6 : route6 f
  · obtain ⟨h20, k20, p20⟩ := jumpAt entry k19 20 38 2 58 .e true rfl p19
      (flag2.trans (by rw [ipv6]; rfl)) rfl
    obtain ⟨u, done, finish⟩ := reject entry k20 p20 memory zero
    exact ⟨u, by simpa [tail6, ipv6] using (h19.append h20).append done,
      by simpa [accepts6, show f.presence[2] = false from ipv6] using finish⟩
  · obtain ⟨h20, k20, p20⟩ := jumpAt entry k19 20 21 2 58 .e false rfl p19
      (flag2.trans (by rw [ipv6]; rfl)) rfl
    obtain ⟨h21, k21, p21, z21⟩ := testPresenceAt entry k20 21 22 8 rfl p20 rfl
    have flag3 : (testPresenceState _ 8 (sitePC s.rip 22)).flags.zf = !f.presence[3] := z21.trans ((congrArg (fun v => Value.trunc .b (v &&& 8#64) == 0#64) presence).trans
      (testFlag f.presence 3))
    have leading := (h19.append h20).append h21
    have v6 : f.presence[2] = true := ipv6
    cases specific : f.presence[3]
    · obtain ⟨h22, k22, p22⟩ := jumpAt entry k21 22 23 2 11 .ne false rfl p21
        (by rw [Cc.eval, flag3, specific] <;> rfl) rfl
      obtain ⟨h23, k23, p23, z23⟩ := testPresenceAt entry k22 23 24 2 rfl p22 rfl
      have flag1 : (testPresenceState _ 2 (sitePC s.rip 24)).flags.zf = !f.presence[1] := z23.trans ((congrArg (fun v => Value.trunc .b (v &&& 2#64) == 0#64) presence).trans
        (testFlag f.presence 1))
      have leading := (leading.append h22).append h23
      cases inherit : f.presence[1]
      · obtain ⟨h24, k24, p24⟩ := jumpAt entry k23 24 38 2 48 .e true rfl p23
          (flag1.trans (by rw [inherit]; rfl)) rfl
        obtain ⟨u, done, finish⟩ := reject entry k24 p24 memory zero
        exact ⟨u, by simpa [tail6, ipv6, specific, inherit] using (leading.append h24).append done,
          by simpa [accepts6, v6, selectedPort6, specific, inherit] using finish⟩
      · obtain ⟨h24, k24, p24⟩ := jumpAt entry k23 24 25 2 48 .e false rfl p23
          (flag1.trans (by rw [inherit]; rfl)) rfl
        obtain ⟨h25, k25, p25⟩ := loadAt entry k24 25 26 88 4 .q .rdx f.port4 rfl p24
          (nextSite s.rip 25 26 4 rfl) (Or.inr (Or.inr rfl)) (by decide) (by decide)
          (by rw [Value.writeView_q]; rfl)
        obtain ⟨h26, k26, p26⟩ := branchForward entry k25 26 28 2 4 rfl p25 rfl
        have port : f.port4 = selectedPort6 f := by simp [selectedPort6, specific, inherit]
        obtain ⟨u, done, finish⟩ := finishSelected entry k26 p26 memory zero port
        refine ⟨u, ?_, ?_⟩
        · rw [show tail6 f = [19,20,21,22,23,24,25,26] ++ portTail (selectedPort6 f) by simp [tail6, ipv6, specific, inherit, selectedPort6]]
          exact
            ((leading.append h24).append (h25.append h26)).append done
        · change (if selectedPort6 f = 0#64 then _ else _) at finish
          by_cases noPort : selectedPort6 f = 0#64 <;>
            simpa [accepts6, v6, noPort] using finish
    · obtain ⟨h22, k22, p22⟩ := jumpAt entry k21 22 27 2 11 .ne true rfl p21
        (by rw [Cc.eval, flag3, specific] <;> rfl) rfl
      obtain ⟨h27, k27, p27⟩ := loadAt entry k22 27 28 112 4 .q .rdx f.port6 rfl p22
        (nextSite s.rip 27 28 4 rfl) (Or.inr (Or.inr rfl)) (by decide) (by decide)
        (by rw [Value.writeView_q]; rfl)
      have port : f.port6 = selectedPort6 f := by simp [selectedPort6, specific]
      obtain ⟨u, done, finish⟩ := finishSelected entry k27 p27 memory zero port
      refine ⟨u, ?_, ?_⟩
      · rw [show tail6 f = [19,20,21,22,27] ++ portTail (selectedPort6 f) by simp [tail6, ipv6, specific, selectedPort6]]
        exact
          ((leading.append h22).append h27).append done
      · change (if selectedPort6 f = 0#64 then _ else _) at finish
        by_cases noPort : selectedPort6 f = 0#64 <;>
          simpa [accepts6, v6, noPort] using finish

def rendered (s : Cpu) : Mem :=
  let f := fields s.mem (source s)
  if accepts4 f then finishIPv4 s else if accepts6 f then finishIPv6 s else clearOutput s

theorem native_enr {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∃ u, Segment s s u (route (fields s.mem (source s))) ∧
      Finished s u (rendered s) (reference (fields s.mem (source s))).1 := by
  let f := fields s.mem (source s)
  obtain ⟨t, first, stable, pc, memory, presence, zeroAcc⟩ := start entry
  obtain ⟨h6, k6, p6⟩ := copyPresenceAt entry stable 6 7 rfl pc rfl
  obtain ⟨h7, k7, p7⟩ := maskAt entry k6 7 8 3 rfl p6 rfl
  obtain ⟨h8, k8, p8, z8⟩ := compareAt entry k7 8 9 3 rfl p7 rfl
  have clipped (v : Val) :
      ((Value.trunc .d (Value.trunc .d v &&& 3#64)).truncate 32 == 3#32) = (v &&& 3#64 == 3#64) := by
    have narrow (a : BitVec 4) : Value.trunc .d (a.zeroExtend 64) = a.zeroExtend 64 := by
      have mask : a.zeroExtend 64 &&& 0xffffffff#64 = a.zeroExtend 64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro k bound
        simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, bound, decide_true, Bool.true_and]
        by_cases small : k < 4
        · have fit : k < 32 := by omega
          have bit : (0xffffffff#64).getLsbD k = true := by
            change ((BitVec.allOnes 32).zeroExtend 64).getLsbD k = true
            simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, bound, BitVec.getLsbD_allOnes, fit, decide_true, Bool.and_self]
          rw [bit, Bool.and_true]
        · rw [BitVec.getLsbD_of_ge a k (by omega), Bool.false_and]
      exact mask
    have low : ∀ a : BitVec 4, ((a.zeroExtend 64).truncate 32 == 3#32) = (a == 3#4) := by
      decide +kernel
    have reg (a : Val) : (Value.trunc .d a).setWidth 4 = a.setWidth 4 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k fit
      have lo : k < 32 := by omega
      simp only [BitVec.getLsbD_setWidth, fit, decide_true, Bool.true_and, Bool.and_true, Value.trunc, show Size.d.mask = 0xffffffff#64 by rfl, BitVec.getLsbD_and,
        show (0xffffffff#64).getLsbD k = true from by
          change ((BitVec.allOnes 32).zeroExtend 64).getLsbD k = true
          simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, lo, show k < 64 by omega, decide_true, Bool.and_self]]
    rw [show 3#64 = (3#4).zeroExtend 64 by rfl, Discv5.ENREndpoint.low_mask, narrow, reg,
      Discv5.ENREndpoint.low_mask, Discv5.ENREndpoint.zeroExtend_eq]
    exact low _
  have tested :
      (compareState (andState (writeRegPC t .rdx (Value.trunc .d t.regs.rcx) (sitePC s.rip 7)) 3 (sitePC s.rip 8))
        3 (sitePC s.rip 9)).flags.zf = route4 f := by
    rw [z8]
    change ((Value.trunc .d (Value.trunc .d t.regs.rcx &&& 3#64)).truncate 32 == 3#32) = _
    rw [clipped, presence]
    rfl
  have accepted : accepts4 f = (route4 f && (f.port4 != 0#64)) := by
    unfold accepts4 route4
    rw [flags4]
  by_cases mask : route4 f = true
  · obtain ⟨h9, k9, p9⟩ := jumpAt entry k8 9 10 2 32 .ne false rfl p8
      (congrArg Bool.not (tested.trans mask)) rfl
    obtain ⟨h10, k10, p10⟩ := loadAt entry k9 10 11 88 4 .q .rdx f.port4 rfl p9
      (nextSite s.rip 10 11 4 rfl) (Or.inr (Or.inr rfl)) (by decide) (by decide)
      (by rw [Value.writeView_q]; rfl)
    obtain ⟨h11, k11, p11, z11⟩ := testAt entry k10 11 12 rfl p10 rfl
    by_cases zero : f.port4 = 0#64
    · obtain ⟨h12, k12, p12⟩ := jumpAt entry k11 12 19 2 23 .e true rfl p11
        (z11.trans (by change (f.port4 == 0#64) = true; simp [zero])) rfl
      obtain ⟨u, done, finish⟩ := path6 entry k12 p12 memory presence zeroAcc
      refine ⟨u, ?_, ?_⟩
      · have h := (((((first.append h6).append h7).append h8).append h9).append
            (h10.append h11)).append (h12.append done)
        change Segment s s u (route f)
        simpa [route, mask, zero, List.append_assoc, f] using h
      · have no : accepts4 f = false := by simp [accepted, zero]
        change Finished s u (rendered s) (reference f).1
        unfold rendered reference
        change Finished s u (if accepts4 f then _ else _) (if accepts4 f then _ else _ : Val × Endpoint).1
        rw [no]
        by_cases six : accepts6 (fields s.mem (source s)) = true
        · simpa [six, f] using finish
        · simpa [six, f] using finish
    · obtain ⟨h12, k12, p12⟩ := jumpAt entry k11 12 13 2 23 .e false rfl p11
        (z11.trans (by change (f.port4 == 0#64) = false; simp [zero])) rfl
      obtain ⟨u, done, finish⟩ := success4 entry k12 p12 memory rfl
      refine ⟨u, ?_, ?_⟩
      · have h := (((((first.append h6).append h7).append h8).append h9).append
            (h10.append h11)).append (h12.append done)
        change Segment s s u (route f)
        simpa [route, mask, zero, List.append_assoc] using h
      · have yes : accepts4 f = true := by simp [accepted, mask, zero]
        change Finished s u (rendered s) (reference f).1
        unfold rendered reference
        change Finished s u (if accepts4 f then _ else _) (if accepts4 f then _ else _ : Val × Endpoint).1
        simpa [yes] using finish
  · have no : route4 f = false := Bool.eq_false_iff.mpr mask
    obtain ⟨h9, k9, p9⟩ := jumpAt entry k8 9 19 2 32 .ne true rfl p8
      (congrArg Bool.not (tested.trans no)) rfl
    obtain ⟨u, done, finish⟩ := path6 entry k9 p9 memory presence zeroAcc
    refine ⟨u, ?_, ?_⟩
    · change Segment s s u (route f)
      simpa [route, no, List.append_assoc, f] using ((((first.append h6).append h7).append h8).append h9).append done
    · have no4 : accepts4 f = false := by simp [accepted, no]
      change Finished s u (rendered s) (reference f).1
      unfold rendered reference
      change Finished s u (if accepts4 f then _ else _) (if accepts4 f then _ else _ : Val × Endpoint).1
      rw [no4]
      by_cases six : accepts6 (fields s.mem (source s)) = true
      · simpa [six, f] using finish
      · simpa [six, f] using finish

end Discv5.ENREndpoint.X86_64

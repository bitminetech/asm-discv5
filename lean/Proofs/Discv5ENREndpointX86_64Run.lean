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
  ((((clearOutput s).writeN (destination s) v.port6 8).writeN (destination s + 8#64) 6 8).writeN
    (destination s + 16#64) v.ip6Low 8).writeN (destination s + 24#64) v.ip6High 8

private theorem start {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∃ t, Segment s s t [0,1,2,3,4,5] ∧ Stable s t ∧ t.rip = sitePC s.rip 6 ∧
      t.mem = clearOutput s ∧ t.regs.rcx = (fields s.mem (source s)).presence := by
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
    by simp [writeRegPC, memoryUpdate, clearOutput, xorState], rfl⟩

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
    (pc : t.rip = sitePC s.rip 26) (memory : t.mem = clearOutput s)
    (port : t.regs.rdx = (fields s.mem (source s)).port6) :
    ∃ u, Segment s t u [26,27,28,29,30,31,32,33] ∧ Finished s u (finishIPv6 s) 1 := by
  let f := fields s.mem (source s)
  obtain ⟨h26, k26, p26⟩ := storeAt entry stable 26 27 0 3 .q .rdx f.port6 rfl pc
    (nextSite s.rip 26 27 3 rfl) (by simpa [Cpu.getReg, Regs.get] using port) (by decide)
  obtain ⟨h27, k27, p27⟩ := storeImmAt entry k26 27 28 8 8 6 rfl p26
    (nextSite s.rip 27 28 8 rfl) (by decide)
  obtain ⟨h28, k28, p28⟩ := loadAt entry k27 28 29 96 4 .q .rdx f.ip6Low rfl p27
    (nextSite s.rip 28 29 4 rfl) (Or.inr (Or.inr rfl)) (by decide) (by decide) (by rw [Value.writeView_q]; rfl)
  obtain ⟨h29, k29, p29⟩ := storeAt entry k28 29 30 16 4 .q .rdx f.ip6Low rfl p28
    (nextSite s.rip 29 30 4 rfl) (by simp [writeRegPC, Cpu.getReg, Regs.get, Regs.set]) (by decide)
  obtain ⟨h30, k30, p30⟩ := loadAt entry k29 30 31 104 4 .q .rdx f.ip6High rfl p29
    (nextSite s.rip 30 31 4 rfl) (Or.inr (Or.inr rfl)) (by decide) (by decide) (by rw [Value.writeView_q]; rfl)
  obtain ⟨h31, k31, p31⟩ := storeAt entry k30 31 32 24 4 .q .rdx f.ip6High rfl p30
    (nextSite s.rip 31 32 4 rfl) (by simp [writeRegPC, Cpu.getReg, Regs.get, Regs.set]) (by decide)
  obtain ⟨h32, k32, p32⟩ := successAt entry k31 32 33 rfl p31 rfl
  have h33 := retAt entry k32 33 rfl p32
  exact ⟨_, (((((h26.append h27).append h28).append h29).append h30).append h31).append (h32.append h33),
    finished entry k32 (by simp [memoryUpdate, writeRegPC, memory, f, finishIPv6]) rfl⟩

private theorem reject {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t)
    (pc : t.rip = sitePC s.rip 34) (memory : t.mem = clearOutput s) :
    ∃ u, Segment s t u [34,35] ∧ Finished s u (clearOutput s) 0 := by
  obtain ⟨h34, k34, p34, z34⟩ := xorAt entry stable 34 35 rfl pc rfl
  exact ⟨_, h34.append (retAt entry k34 35 rfl p34), finished entry k34 memory z34⟩

private theorem path6 {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t)
    (pc : t.rip = sitePC s.rip 19) (memory : t.mem = clearOutput s)
    (presence : t.regs.rcx = (fields s.mem (source s)).presence) :
    ∃ u, Segment s t u (tail6 (fields s.mem (source s))) ∧
      if accepts6 (fields s.mem (source s)) then Finished s u (finishIPv6 s) 1
      else Finished s u (clearOutput s) 0 := by
  let f := fields s.mem (source s)
  obtain ⟨h19, k19, p19⟩ := copyPresenceAt entry stable 19 20 rfl pc rfl
  obtain ⟨h20, k20, p20⟩ := maskAt entry k19 20 21 12 rfl p19 rfl
  obtain ⟨h21, k21, p21, z21⟩ := compareAt entry k20 21 22 12 rfl p20 rfl
  have testPresence :
      (compareState (andState (writeRegPC t .rdx t.regs.rcx (sitePC s.rip 20)) 12 (sitePC s.rip 21))
        12 (sitePC s.rip 22)).flags.zf = route6 f := by
    rw [z21]
    change (t.regs.rcx &&& 12#64 == 12#64) = _
    rw [presence]
    rfl
  have accepted : accepts6 f = (route6 f && (f.port6 != 0#64)) := by
    unfold accepts6 route6
    rw [flags6]
  by_cases mask : route6 f = true
  · obtain ⟨h22, k22, p22⟩ := jumpAt entry k21 22 23 2 42 .ne false rfl p21
      (congrArg Bool.not (testPresence.trans mask)) rfl
    obtain ⟨h23, k23, p23⟩ := loadAt entry k22 23 24 112 4 .q .rdx f.port6 rfl p22
      (nextSite s.rip 23 24 4 rfl) (Or.inr (Or.inr rfl)) (by decide) (by decide)
      (by rw [Value.writeView_q]; rfl)
    obtain ⟨h24, k24, p24, z24⟩ := testAt entry k23 24 25 rfl p23 rfl
    by_cases zero : f.port6 = 0#64
    · obtain ⟨h25, k25, p25⟩ := jumpAt entry k24 25 34 2 33 .e true rfl p24
        (z24.trans (by change (f.port6 == 0#64) = true; simp [zero])) rfl
      obtain ⟨u, done, finish⟩ := reject entry k25 p25 memory
      refine ⟨u, ?_, ?_⟩
      · have h := ((((h19.append h20).append h21).append h22).append (h23.append h24)).append (h25.append done)
        change Segment s t u (tail6 f)
        simpa [tail6, mask, zero] using h
      · change if accepts6 f then _ else _
        simpa [accepted, mask, zero] using finish
    · obtain ⟨h25, k25, p25⟩ := jumpAt entry k24 25 26 2 33 .e false rfl p24
        (z24.trans (by change (f.port6 == 0#64) = false; simp [zero])) rfl
      obtain ⟨u, done, finish⟩ := success6 entry k25 p25 memory rfl
      refine ⟨u, ?_, ?_⟩
      · have h := ((((h19.append h20).append h21).append h22).append (h23.append h24)).append (h25.append done)
        change Segment s t u (tail6 f)
        simpa [tail6, mask, zero] using h
      · change if accepts6 f then _ else _
        simpa [accepted, mask, zero] using finish
  · have no : route6 f = false := Bool.eq_false_iff.mpr mask
    obtain ⟨h22, k22, p22⟩ := jumpAt entry k21 22 34 2 42 .ne true rfl p21
      (congrArg Bool.not (testPresence.trans no)) rfl
    obtain ⟨u, done, finish⟩ := reject entry k22 p22 memory
    refine ⟨u, ?_, ?_⟩
    · change Segment s t u (tail6 f)
      simpa [tail6, no] using
        ((((h19.append h20).append h21).append h22).append done)
    · change if accepts6 f then _ else _
      simpa [accepted, no] using finish

def rendered (s : Cpu) : Mem :=
  let f := fields s.mem (source s)
  if accepts4 f then finishIPv4 s else if accepts6 f then finishIPv6 s else clearOutput s

theorem native_enr {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∃ u, Segment s s u (route (fields s.mem (source s))) ∧
      Finished s u (rendered s) (reference (fields s.mem (source s))).1 := by
  let f := fields s.mem (source s)
  obtain ⟨t, first, stable, pc, memory, presence⟩ := start entry
  obtain ⟨h6, k6, p6⟩ := copyPresenceAt entry stable 6 7 rfl pc rfl
  obtain ⟨h7, k7, p7⟩ := maskAt entry k6 7 8 3 rfl p6 rfl
  obtain ⟨h8, k8, p8, z8⟩ := compareAt entry k7 8 9 3 rfl p7 rfl
  have tested :
      (compareState (andState (writeRegPC t .rdx t.regs.rcx (sitePC s.rip 7)) 3 (sitePC s.rip 8))
        3 (sitePC s.rip 9)).flags.zf = route4 f := by
    rw [z8]
    change (t.regs.rcx &&& 3#64 == 3#64) = _
    rw [presence]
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
      obtain ⟨u, done, finish⟩ := path6 entry k12 p12 memory presence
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
    obtain ⟨u, done, finish⟩ := path6 entry k9 p9 memory presence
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

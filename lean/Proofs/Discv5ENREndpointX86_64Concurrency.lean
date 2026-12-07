import Proofs.Discv5ENREndpointX86_64Control
import Proofs.Discv5IPLANX86_64Memory

namespace Discv5.ENREndpoint.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private inductive Allowed : Instr → Prop where
  | readOnly {i : Instr} (plain : Discv5.IPLAN.X86_64.ReadOnly i)
      (sameRead : ∀ s, (Discv5.IPLAN.X86_64.observe s i).read = (observe s i).read) : Allowed i
  | loadD (dst : GPR) (ea : Ea) (n : Nat) (unlocked : ea.lock = false) :
      Allowed ⟨.mov .d (.reg dst) (.mem ea), n⟩
  | store (sz : Size) (ea : Ea) (src : GPR) (n : Nat) (unlocked : ea.lock = false) :
      Allowed ⟨.mov sz (.mem ea) (.reg src), n⟩
  | storeImm (ea : Ea) (v : Val) (n : Nat) (unlocked : ea.lock = false) :
      Allowed ⟨.mov .q (.mem ea) (.imm v), n⟩

private theorem instructions_allowed {i : Instr} (member : i ∈ instructions) : Allowed i := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact .store _ _ _ _ rfl | exact .storeImm _ _ _ rfl | exact .loadD _ _ _ rfl |
    exact .readOnly (by constructor) (fun _ => rfl)

private theorem fetch_allowed {base : Val} {s : Cpu} {inst : Instr}
    (loaded : ImageLoaded base s.mem) (h : fetch base s = some inst) : Allowed inst := by
  dsimp only [fetch] at h
  split at h
  case isTrue inside =>
    rw [loaded] at h
    have member : some inst ∈ offsets.map (fun i => decode (Image.x86_64.drop i)) :=
      List.mem_map.mpr ⟨_, inside, h⟩
    rw [decodedImage] at member
    obtain ⟨original, listed, same⟩ := List.mem_map.mp member
    exact instructions_allowed (Option.some.inj same ▸ listed)
  case isFalse => contradiction

private def ReadEq (m n : Mem) : Prop := ∀ a, m.read a = n.read a

private theorem readEq_patch {m m' : Mem} (same : ReadEq m m') (a : Val) (b : BitVec 8) :
    ReadEq (m.write a b) (m'.write a b) := by
  intro p
  by_cases eq : p = a
  · subst p
    simp
  · simpa only [Mem.read_write_ne _ _ _ _ eq] using same p

private theorem write_commute (m : Mem) (a p : Val) (b v : BitVec 8) (apart : a ≠ p) :
    ReadEq ((m.write a b).write p v) ((m.write p v).write a b) := by
  intro q
  by_cases left : q = a
  · subst q
    simp [apart]
  · by_cases right : q = p
    · subst q
      simp [apart.symm]
    · simp [left, right]

private theorem writeN_commute {m m' : Mem} {a : Val} {b : BitVec 8}
    (same : ReadEq m' (m.write a b)) (p v : Val) (n : Nat)
    (away : ∀ i < n, a ≠ p + BitVec.ofNat 64 i) :
    ReadEq (m'.writeN p v n) ((m.writeN p v n).write a b) := by
  induction n generalizing m m' p v with
  | zero => exact same
  | succ n ih =>
    have head : a ≠ p := by simpa using away 0 (by omega)
    have tail (i : Nat) (inside : i < n) : a ≠ p + 1#64 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact away (1+i) (by omega)
    let w := v.setWidth 8
    have edge : ReadEq (m'.write p w) ((m.write p w).write a b) :=
      fun q => (readEq_patch same p w q).trans (write_commute m a p b w head q)
    exact ih edge _ _ tail

private theorem obs_memory (s : Cpu) (m : Mem) (i : Instr) :
    observe {s with mem := m} i = observe s i := by
  unfold observe
  split <;> rfl

private theorem step_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) {i : Instr} (allowed : Allowed i) (live : s.ms = none)
    (noRead : ∀ p n, (observe s i).read = some (p, n) → ∀ k < n, p + BitVec.ofNat 64 k ≠ a)
    (noWrite : ∀ p n, (observe s i).write = some (p, n) → ∀ k < n, a ≠ p + BitVec.ofNat 64 k) :
    RelatedPatch (step i s) (step i t) a b := by
  let m := t.mem
  have same : ReadEq m (s.mem.write a b) := related.2
  have tEq : t = {s with mem := m} := related.1
  have running : ({s with mem := m} : Cpu).ms = none := live
  rw [tEq]
  cases allowed with
  | readOnly readOnly observations =>
    have reads : Discv5.IPLAN.X86_64.SameRead s m i := by
      intro p n trace k valid
      rw [observations] at trace
      rw [same, Mem.read_write_ne _ _ _ _ (noRead p n trace k valid)]
    rw [readOnly.replaceMemory reads]
    exact ⟨rfl, by rw [readOnly.memEffect]; exact same⟩
  | loadD dst ea n unlocked =>
    rw [step_mov_reg_mem .d dst ea live unlocked, step_mov_reg_mem .d dst ea running unlocked]
    let p := ea.addr s (s.rip + BitVec.ofNat 64 n)
    have input : m.readSize .d p = s.mem.readSize .d p := by
      apply readN_congr
      intro j hj
      rw [same, Mem.read_write_ne _ _ _ _ (noRead p 4 rfl j hj)]
    refine ⟨?_, same⟩
    change ({s with
      regs := s.regs.set dst (Value.writeView .d (s.regs.get dst) (m.readSize .d p))
      rip := s.rip + BitVec.ofNat 64 n
      mem := m} : Cpu) = _
    rw [input]
  | store sz ea src n unlocked =>
    rw [step_mov_mem_reg sz ea src live unlocked, step_mov_mem_reg sz ea src running unlocked]
    exact ⟨rfl, writeN_commute same _ _ _ (noWrite _ _ rfl)⟩
  | storeImm ea v n unlocked =>
    rw [step_storeImm s n ea v live unlocked, step_storeImm _ n ea v running unlocked]
    exact ⟨rfl, writeN_commute same _ _ _ (noWrite _ _ rfl)⟩

private theorem memory_frame {s : Cpu} {i : Instr} (allowed : Allowed i) (live : s.ms = none)
    (address : Val)
    (outside : ∀ p n, (observe s i).write = some (p, n) → ∀ j < n, address ≠ p + BitVec.ofNat 64 j) :
    (step i s).mem.read address = s.mem.read address := by
  cases allowed with
  | readOnly plain _ => rw [plain.memEffect]
  | loadD dst ea n unlocked =>
    rw [step_mov_reg_mem .d dst ea live unlocked]
  | store width ea src n unlocked =>
    rw [step_mov_mem_reg width ea src live unlocked]
    exact writeN_frame s.mem _ address _ width.bytes (outside _ _ rfl)
  | storeImm ea v n unlocked =>
    rw [step_storeImm s n ea v live unlocked]
    exact writeN_frame s.mem _ address v 8 (outside _ _ rfl)

private theorem step_image {g : Grants} {s t : Cpu} {i : Instr} (entry : Entry g s)
    (loaded : ImageLoaded s.rip t.mem) (live : t.ms = none) (fetched : fetch s.rip t = some i)
    (bounds : Granted g s (observe t i)) : ImageLoaded s.rip (step i t).mem := by
  unfold ImageLoaded memoryImage
  refine Eq.trans ?_ loaded
  apply List.map_congr_left
  intro off h
  have ins := region_offset (code s) entry.codeValid off (List.mem_range.mp h)
  rw [memory_frame (fetch_allowed loaded fetched) live _]
  intro p n event k fit eq
  exact entry.separateCode _ ins (eq.symm ▸ (bounds.2.2 p n event k fit).1)

theorem Replay.loaded {g : Grants} {s t u : Cpu} {events : List Observation}
    (entry : Entry g s) (run : Replay s.rip (continuation s) t events u)
    (image : ImageLoaded s.rip t.mem) (allowed : ∀ event ∈ events, Granted g s event) :
    ImageLoaded s.rip u.mem := by
  induction run with
  | done => exact image
  | next live _ fetched _ ih =>
    exact ih (step_image entry image live fetched (allowed _ (List.mem_cons_self ..)))
      (fun event member => allowed event (List.mem_cons_of_mem _ member))

private theorem fetch_peer {g : Grants} {s t u : Cpu} (entry : Entry g s) (a : Val) (b : BitVec 8)
    (related : RelatedPatch t u a b) (outside : ¬(code s).Contains a) :
    fetch s.rip u = fetch s.rip t := by
  have pc := congrArg Cpu.rip related.1
  have same : memoryImage s.rip u.mem = memoryImage s.rip t.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    have inCode := region_offset (code s) entry.codeValid i (List.mem_range.mp member)
    have apart (eq : s.rip + BitVec.ofNat 64 i = a) : False := outside (eq ▸ inCode)
    rw [related.2, Mem.read_write_ne _ _ _ _ apart]
  unfold fetch
  rw [pc, same]

theorem Replay.peer {g : Grants} {s t u : Cpu} {events : List Observation}
    (entry : Entry g s) (run : Replay s.rip (continuation s) t events u)
    (image : ImageLoaded s.rip t.mem) (allowed : ∀ event ∈ events, Granted g s event)
    (a : Val) (b : BitVec 8) (outside : Outside s a) {patched : Cpu}
    (related : RelatedPatch t patched a b) :
    ∃ peer, Replay s.rip (continuation s) patched events peer ∧ RelatedPatch u peer a b := by
  induction run generalizing patched with
  | done => exact ⟨patched, .done _, related⟩
  | @next current _ i rest live before fetched _ ih =>
    have granted := allowed _ (List.mem_cons_self ..)
    have next := step_peer related (fetch_allowed image fetched) live
      (fun p n read j fit eq => (granted.2.1 p n read j fit).1.elim
        (fun h => outside.2.1 (eq ▸ h)) (fun h => outside.2.2.2 (eq ▸ h)))
      (fun p n write j fit eq => outside.2.2.1 (eq.symm ▸ (granted.2.2 p n write j fit).1))
    obtain ⟨endPeer, path, relation⟩ := ih (step_image entry image live fetched granted)
      (fun e mem => allowed e (List.mem_cons_of_mem _ mem)) next
    have live' : patched.ms = none := (congrArg Cpu.ms related.1).trans live
    have pc := congrArg Cpu.rip related.1
    have fetch' : fetch s.rip patched = some i := (fetch_peer entry a b related outside.1).trans fetched
    have obs : observe patched i = observe current i :=
      (congrArg (fun c => observe c i) related.1).trans (obs_memory current patched.mem i)
    refine ⟨endPeer, ?_, relation⟩
    rw [← obs]
    exact .next live' (fun hit => before (pc.symm.trans hit)) fetch' path

end Discv5.ENREndpoint.X86_64

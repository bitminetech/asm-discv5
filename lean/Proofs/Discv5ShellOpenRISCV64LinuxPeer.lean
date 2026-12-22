import Proofs.Discv5ShellOpenRISCV64LinuxGrants
import Proofs.Discv5StoreBERISCV64Contract
import Proofs.Discv5ShellSendRISCV64LinuxFetch

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)
open Discv5.StoreBE.RISCV64 (patchRAM_outside)

set_option maxRecDepth 14000

def Peer (place : Placement) (owner : Machine) (physical : Address) : Prop :=
  place.ordinary physical ∧ ¬WritableBacking place owner physical ∧
  ∀ a, inRegions (stableRegions owner) a → place.backing a ≠ physical

def patch (s : Machine) (a : Address) (b : BitVec 8) : Machine :=
  {s with mem := s.mem.insert a.toNat b}

theorem patchMemory {s : Machine} {p a : Address} {b : BitVec 8} (apart : p ≠ a) :
    (patch s a b).mem[p.toNat]? = s.mem[p.toNat]? :=
  patchRAM_outside _ _ _ _ (fun eq => apart (BitVec.eq_of_toNat_eq eq))

theorem patchPut (s : Machine) (a : Address) (b : BitVec 8) (reg : Register) (v : RegisterType reg) :
    put (patch s a b) reg v = patch (put s reg v) a b := rfl

set_option linter.unusedSimpArgs false

private theorem readRegMemory (s : Machine) (alter : RAM → RAM) (reg : Register) :
    (LeanRV64D.readReg reg).run ({s with mem := alter s.mem}) =
      match (LeanRV64D.readReg reg).run s with
      | .ok value next => .ok value ({next with mem := alter next.mem})
      | .error err next => .error err ({next with mem := alter next.mem}) := by
  unfold LeanRV64D.readReg Sail.ConcurrencyInterfaceV1.PreSail.readReg
  rw [run_bind, run_bind]
  have readState (t : Machine) : (get : SailM Machine).run t = .ok t t := rfl
  rw [readState, readState]
  cases h : s.regs.get? reg <;> simp only [h] <;> rfl

theorem rXMemory (s : Machine) (alter : RAM → RAM) (reg : regidx) :
    (rX_bits reg).run ({s with mem := alter s.mem}) =
      match (rX_bits reg).run s with
      | .ok value next => .ok value ({next with mem := alter next.mem})
      | .error err next => .error err ({next with mem := alter next.mem}) := by
  obtain ⟨reg⟩ := reg
  change (rX (.Regno (Sail.BitVec.toNatInt reg))).run ({s with mem := alter s.mem}) =
    match (rX (.Regno (Sail.BitVec.toNatInt reg))).run s with
    | .ok value next => .ok value ({next with mem := alter next.mem})
    | .error err next => .error err ({next with mem := alter next.mem})
  generalize Sail.BitVec.toNatInt reg = k
  simp only [rX]
  generalize k.toNat = n
  have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
      n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨
      n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨
      n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨
      n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨
      n = 30 ∨ 31 ≤ n := by omega
  rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | large
  all_goals try rfl
  all_goals try
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 31 := ⟨n - 31, by omega⟩
  all_goals
    simp only [run_bind]
    try dsimp only
    rw [readRegMemory]
    split <;> rename_i eq <;> split at eq <;> simp_all only [EStateM.Result.ok.injEq, EStateM.Result.error.injEq, reduceCtorEq] <;> rw [← eq.2] <;> rfl

theorem rXPatch (s : Machine) (a : Address) (b : BitVec 8) (reg : regidx) :
    (rX_bits reg).run (patch s a b) =
      match (rX_bits reg).run s with
      | .ok value next => .ok value (patch next a b)
      | .error err next => .error err (patch next a b) :=
  rXMemory s (fun ram => ram.insert a.toNat b) reg

theorem rX_setMemory {s : Machine} {reg : regidx} {value : Address}
    (read : (rX_bits reg).run s = .ok value s) (ram : RAM) :
    (rX_bits reg).run {s with mem := ram} = .ok value {s with mem := ram} := by
  rw [rXMemory s (fun _ => ram) reg, read]

theorem readGPR_setMemory (s : Machine) (ram : RAM) (reg : regidx) :
    readGPR {s with mem := ram} reg = readGPR s reg := by
  unfold readGPR
  rw [rXMemory s (fun _ => ram) reg]
  cases (rX_bits reg).run s <;> rfl

theorem readGPRPatch (s : Machine) (a : Address) (b : BitVec 8) (reg : regidx) :
    readGPR (patch s a b) reg = readGPR s reg := by
  unfold readGPR
  rw [rXPatch]
  cases (rX_bits reg).run s <;> rfl

@[simp] theorem patchReadable (s : Machine) (a : Address) (b : BitVec 8) :
    readableRegions (patch s a b) = readableRegions s := rfl

@[simp] theorem patchWritable (s : Machine) (a : Address) (b : BitVec 8) :
    writableRegions (patch s a b) = writableRegions s := rfl

theorem patchKnown {s : Machine} {rf : Registers} (known : agrees s rf) (a : Address) (b : BitVec 8) :
    agrees (patch s a b) rf := by
  intro g
  have read := known g
  cases g <;> exact read

theorem peerReadAway {place : Placement} {initial : Machine} {v a : Address}
    (peer : Peer place initial a) (loan : inRegions (readableRegions initial) v) :
    place.backing v ≠ a := by
  intro alias
  obtain ⟨region, member, inside⟩ := loan
  simp only [readableRegions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact peer.2.1 ⟨v, ⟨frame initial, by simp [writableRegions], inside⟩, alias⟩
  · exact peer.2.1 ⟨v, ⟨context initial, by simp [writableRegions], inside⟩, alias⟩
  · exact peer.2.2 v ⟨input initial, by simp [stableRegions], inside⟩ alias

theorem patchWordRead {place : Placement} {initial s : Machine}
    {a address : Address} {b : BitVec 8} (peer : Peer place initial a)
    (loan : ∀ i < 8, inRegions (readableRegions initial) (address + BitVec.ofNat 64 i)) :
    mappedBytes (memoryView place (patch s a b)) address 8 = mappedBytes (memoryView place s) address 8 := by
  apply Discv5.ShellSend.RISCV64.Linux.bytesViewSame
  intro i inside
  exact congrArg (fun b => b.getD 0) (patchMemory (peerReadAway peer (loan i inside)))

theorem Entry.patched {place : Placement} {ep : UDPEndpoint} {initial : Machine} {a : Address}
    (entry : Entry place ep initial) (peer : Peer place initial a) (b : BitVec 8) :
    Entry place ep (patch initial a b) := by
  have runtime (current : Machine) (stable : RuntimeStable place (patch initial a b) current) :
      RuntimeStable place initial current :=
    ⟨stable.1, stable.2.1, (MetadataFrame.insert peer.1 b).trans stable.2.2⟩
  refine {entry with
    generalRegisters := by
      intro r
      obtain ⟨value, read⟩ := entry.generalRegisters r
      exact ⟨value, by rw [rXPatch, read]⟩
    extensions := fun t stable => entry.extensions t (runtime t stable)
    callerImage := ?_
    sockaddrImage := ?_
    endpointImage := ?_
    dataProfile := fun t stable => entry.dataProfile t (runtime t stable)
    dataUnmasked := fun t stable v grant => entry.dataUnmasked t (runtime t stable) v grant
    fetchRAM := fun t stable v w width grant => entry.fetchRAM t (runtime t stable) v w width grant
    loadRAM := fun t stable v w width aligned grant => entry.loadRAM t (runtime t stable) v w width aligned grant
    storeRAM := fun t stable v w width aligned grant => entry.storeRAM t (runtime t stable) v w width aligned grant
    encoded := ?_}
  · intro i inside
    have extent := entry.valid (code initial) (by simp [stableRegions, executableRegions])
    have fits : i < (code initial).size := Nat.lt_of_lt_of_le inside (show image.length ≤ executableExtent from by decide +kernel)
    have span := offset_in_region extent fits
    have away := peer.2.2 _ ⟨code initial, by simp [stableRegions, executableRegions], span⟩
    change (patch initial a b).mem[(place.backing (pc initial + BitVec.ofNat 64 i)).toNat]?.getD 0 = _
    rw [patchMemory (show place.backing (pc initial + BitVec.ofNat 64 i) ≠ a from away)]
    exact entry.callerImage i inside
  · dsimp only
    intro i inside
    have extent := entry.valid (sockaddrCode initial) (by simp [stableRegions, executableRegions])
    have fits : i < (sockaddrCode initial).size := Nat.lt_of_lt_of_le inside (show Discv5.ShellSockaddr.RISCV64.Linux.imageBytes.length ≤ 144 from by decide +kernel)
    have span := offset_in_region extent fits
    have away := peer.2.2 _ ⟨sockaddrCode initial, by simp [stableRegions, executableRegions], span⟩
    change (patch initial a b).mem[(place.backing (sockaddrBase (pc initial) + BitVec.ofNat 64 i)).toNat]?.getD 0 = _
    rw [patchMemory (show place.backing (sockaddrBase (pc initial) + BitVec.ofNat 64 i) ≠ a from away)]
    exact entry.sockaddrImage i inside
  · dsimp only
    intro i inside
    have extent := entry.valid (endpointCode initial) (by simp [stableRegions, executableRegions])
    have fits : i < (endpointCode initial).size := Nat.lt_of_lt_of_le inside (show Discv5.ShellEndpoint.LinuxRISCV64.imageBytes.length ≤ 140 from by decide +kernel)
    have span := offset_in_region extent fits
    have away := peer.2.2 _ ⟨endpointCode initial, by simp [stableRegions, executableRegions], span⟩
    change (patch initial a b).mem[(place.backing (endpointBase (pc initial) + BitVec.ofNat 64 i)).toNat]?.getD 0 = _
    rw [patchMemory (show place.backing (endpointBase (pc initial) + BitVec.ofNat 64 i) ≠ a from away)]
    exact entry.endpointImage i inside
  · have valid := entry.valid (input initial) (by simp [stableRegions])
    have word (off : Nat) (fits : off + 8 ≤ 32) :
        mappedBytes (memoryView place (patch initial a b)) ((input initial).base + BitVec.ofNat 64 off) 8 =
          mappedBytes (memoryView place initial) ((input initial).base + BitVec.ofNat 64 off) 8 :=
      patchWordRead peer (fun i hi =>
        ⟨input initial, by simp [readableRegions], region_span valid fits i hi⟩)
    have first := word 0 (by decide)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at first
    have tag := word 8 (by decide)
    have byte (j : Nat) (fit : j < 16) :
        (memoryView place (patch initial a b)).byteAt ((input initial).base + BitVec.ofNat 64 (16+j)) =
          (memoryView place initial).byteAt ((input initial).base + BitVec.ofNat 64 (16+j)) :=
      congrArg (fun b => b.getD 0) (patchMemory (peerReadAway peer
        ⟨input initial, by simp [readableRegions], offset_in_region valid (show 16+j < 32 by omega)⟩))
    have orig := entry.encoded
    cases ep <;> refine ⟨orig.1, tag.trans orig.2.1, (congrArg (BitVec.truncate 16) first).trans orig.2.2.1,
      fun i => (byte i.val (by have := i.isLt; omega)).trans (orig.2.2.2 i)⟩

theorem Kept.patched {place : Placement} {initial s : Machine} {a : Address} {b : BitVec 8}
    (kept : Kept place initial initial s) :
    Kept place (patch initial a b) (patch initial a b) (patch s a b) := by
  refine ⟨kept.registers, ?_, kept.tags, kept.output, kept.counter, kept.choice⟩
  intro p away
  change (s.mem.insert a.toNat b)[p.toNat]? = (initial.mem.insert a.toNat b)[p.toNat]?
  have away' : ¬WritableBacking place initial p := by
    simpa only [WritableBacking, patchWritable] using away
  rw [Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.getElem?_insert, kept.memory p away']

theorem Kept.peerStep {place : Placement} {initial s : Machine} {a : Address} {b : BitVec 8}
    (kept : Kept place initial initial s) (peer : Peer place initial a) :
    RuntimeStable place initial (patch s a b) → Frame place (patch initial a b) (patch s a b) := by
  intro runtime
  have compatible : MetadataFrame place.ordinary (patch initial a b) (patch s a b) := by
    intro p ordinary
    have same := runtime.2.2 p ordinary
    have apart : p ≠ a := fun eq => ordinary (eq.symm ▸ peer.1)
    exact same.trans (patchMemory apart).symm
  exact ⟨⟨runtime.1, runtime.2.1, compatible⟩, kept.patched.memory⟩

theorem insertIndependent (m : RAM) (p a : Address) (v b : BitVec 8) (apart : p ≠ a) :
    (m.insert a.toNat b).insert p.toNat v = (m.insert p.toNat v).insert a.toNat b := by
  apply Std.ExtHashMap.ext_getElem?
  intro q
  have different : p.toNat ≠ a.toNat := fun h => apart (BitVec.eq_of_toNat_eq h)
  simp only [Std.ExtHashMap.getElem?_insert]
  by_cases left : q = p.toNat
  · subst q
    simp [Ne.symm different]
  · by_cases right : q = a.toNat
    · subst q
      simp [different]
    · simp [Ne.symm left, Ne.symm right]

theorem foldPeer {α : Type} (items : List α) (physical : α → Address) (value : α → BitVec 8)
    (a : Address) (b : BitVec 8) (away : ∀ i ∈ items, physical i ≠ a) (m : RAM) :
    items.foldl (fun mem i => mem.insert (physical i).toNat (value i)) (m.insert a.toNat b) =
      (items.foldl (fun mem i => mem.insert (physical i).toNat (value i)) m).insert a.toNat b := by
  induction items generalizing m with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [insertIndependent _ _ _ _ _ (away i (List.mem_cons_self ..))]
    exact ih (fun j member => away j (List.mem_cons_of_mem i member)) _

private theorem writeRAM_peer (s : Machine) (p a : Address) (b : BitVec 8) (w : Nat)
    (data : BitVec (8 * w)) (away : ∀ i < w, p + BitVec.ofNat 64 i ≠ a) :
    (writeRAM (patch s a b) p w data).mem = (patch (writeRAM s p w data) a b).mem :=
  foldPeer (List.range w) (fun i => p + BitVec.ofNat 64 i) (fun i => (data >>> (8 * i)).setWidth 8)
    a b (fun i mem => away i (List.mem_range.mp mem)) s.mem

private theorem patchGPR (s : Machine) (a : Address) (b : BitVec 8) (g : GPR) (v : Address) :
    g.write (patch s a b) v = patch (g.write s v) a b := by
  cases g <;> rfl

private theorem patchLocalMemory {place : Placement} {ep : UDPEndpoint} {initial s : Machine} {a : Address} {b : BitVec 8} (entry : Entry place ep initial)
    (peer : Peer place initial a) (op : Local) (rf : Registers)
    (store : StoreGranted initial (op.writeAddress rf)) :
    op.memory place rf (patch s a b) = patch (op.memory place rf s) a b := by
  cases op
  all_goals try rfl
  case store src dst imm width =>
    let address := rf dst + imm.signExtend 64
    obtain ⟨aligned, spans⟩ := store address width.bytes rfl
    have widths : width.bytes = 1 ∨ width.bytes = 2 ∨ width.bytes = 4 ∨ width.bytes = 8 := by
      cases width <;> simp [StoreWidth.bytes]
    have backing := entry.contiguous address width.bytes widths
      (.inr (.inr ⟨aligned, fun i hi =>
        by obtain ⟨region, member, inside⟩ := spans i hi; exact ⟨region, by simp [member], inside⟩⟩))
    have away : ∀ i < width.bytes, place.backing address + BitVec.ofNat 64 i ≠ a := by
      intro i hi same
      exact peer.2.1 ⟨_, spans i hi, (backing i hi).trans same⟩
    have same := writeRAM_peer s (place.backing address) a b width.bytes ((rf src).setWidth (8 * width.bytes)) away
    change writeRAM (patch s a b) (place.backing address) width.bytes ((rf src).setWidth (8 * width.bytes)) =
      patch (writeRAM s (place.backing address) width.bytes ((rf src).setWidth (8 * width.bytes))) a b
    unfold writeRAM patch at *
    cases s
    simp_all

private theorem patchDestination {place : Placement} {initial s : Machine} {a : Address} {b : BitVec 8}
    (peer : Peer place initial a) (op : Local) (rf : Registers) (next : Address)
    (loan : LoadGranted initial (op.readAddress rf)) :
    op.destination (memoryView place (patch s a b)) rf next = op.destination (memoryView place s) rf next := by
  cases op
  all_goals try rfl
  case load64 dst src imm =>
    have granted := loan (rf src + imm.signExtend 64) rfl
    change some (dst, mappedBytes (memoryView place (patch s a b)) (rf src + imm.signExtend 64) 8) =
      some (dst, mappedBytes (memoryView place s) (rf src + imm.signExtend 64) 8)
    rw [patchWordRead peer granted.2]

theorem patchAfter {place : Placement} {ep : UDPEndpoint} {initial s : Machine} {a : Address} {b : BitVec 8} (entry : Entry place ep initial)
    (peer : Peer place initial a) (slot : Slot) (rf : Registers)
    (loan : LoadGranted initial ((operation slot).readAddress rf))
    (store : StoreGranted initial ((operation slot).writeAddress rf)) :
    afterNative place (pc initial) slot rf (patch s a b) =
    patch (afterNative place (pc initial) slot rf s) a b := by
  unfold afterNative Local.apply
  rw [patchPut, patchLocalMemory entry peer _ rf store]
  dsimp only
  rw [patchPut, patchDestination peer _ rf _ loan]
  generalize destination : (operation slot).destination (memoryView place (put s .nextPC (fallthroughPC (pc initial) slot)))
    rf (fallthroughPC (pc initial) slot) = selected
  cases selected with
  | none => rfl
  | some pair =>
    obtain ⟨g, v⟩ := pair
    change put (g.write (patch _ a b) v) .PC _ = _
    rw [patchGPR]
    rfl

theorem patchNative {c : Exchange} {place : Placement} {ep : UDPEndpoint} {initial s : Machine} {a : Address} {b : BitVec 8}
    (entry : Entry place ep initial) (kept : Kept place initial initial s)
    (slot : Slot) (ordinary : (siteAt slot).instr ≠ .ECALL ())
    (scalar : ordinaryInstruction (operation slot).lower = true) (rf : Registers) (known : agrees s rf)
    (atPC : s.regs.get? .PC = some (sitePC (pc initial) slot))
    (loan : LoadGranted initial ((operation slot).readAddress rf))
    (store : StoreGranted initial ((operation slot).writeAddress rf))
    (arithmetic : ArithmeticReady (operation slot) rf)
    (aligned : Sail.BitVec.access (nextPC (pc initial) slot rf) 0 = 0#1)
    (peer : Peer place initial a) :
    Replay place c (patch initial a b) (patch s a b) [localObservation slot s] []
      (patch (afterNative place (pc initial) slot rf s) a b) := by
  have patched := nativeStep (entry.patched peer b) kept.patched slot ordinary scalar rf
    (patchKnown known a b) atPC loan store arithmetic aligned
  have observed : localObservation slot (patch s a b) = localObservation slot s := by
    unfold localObservation
    dsimp only
    have ip : pc (patch s a b) = pc s := rfl
    rw [ip]
    generalize (siteAt slot).scalar = instr
    cases instr <;> simp only [accesses, operands, readGPRPatch]
  have same : afterNative place (pc (patch initial a b)) slot rf (patch s a b) =
      patch (afterNative place (pc initial) slot rf s) a b := patchAfter entry peer slot rf loan store
  have actual := patched.replay c
  rw [same, observed] at actual
  exact actual

end Discv5.ShellOpen.RISCV64.Linux

import ImportedProofs.Discv5SendWhoareyouX86_64.Wire
import ImportedProofs.Discv5SendWhoareyouX86_64.Memory
import Proofs.HMACSHA256.RegionSlice

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Copy.X86_64 (readBytes)
open EthLibPacket.Networking.Discv5 (maskingKey)

def scratchRegion (s : Cpu) : Region := ⟨s.regs.rdi, 65536⟩
def challengeRegion (s : Cpu) : Region := ⟨s.regs.rsi, 136⟩
def returnRegion (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def privateStack (s : Cpu) : Region := ⟨s.regs.rsp - 1488#64, 1488⟩

def inputBuffer (s : Cpu) : Region := regionSlice (scratchRegion s) 11016 72
def maskBuffer (s : Cpu) : Region := regionSlice (scratchRegion s) 11096 72
def packetBuffer (s : Cpu) : Region := regionSlice (scratchRegion s) 6776 1304

structure ChallengeLoan (s : Cpu) (challenge : Challenge) : Prop where
  valid : (challengeRegion s).Valid
  key : ∀ i : Fin 16, s.mem.read (s.regs.rsi + BitVec.ofNat 64 i.val) =
    (maskingKey challenge.peer)[i].toBitVec
  endpoint : ∀ i : Fin 32, s.mem.read (s.regs.rsi + 32#64 + BitVec.ofNat 64 i.val) =
    Discv5.SendPacket.endpointBytes challenge.destination challenge.padding i
  target : challenge.destination.wellFormed
  iv : ∀ i : Fin 16, s.mem.read (s.regs.rsi + 72#64 + BitVec.ofNat 64 i.val) = challenge.iv[i].toBitVec
  header : readBytes s.mem (s.regs.rsi + 88#64) 47 = challenge.headerBytes.map UInt8.toBitVec

structure StackLoan (s : Cpu) : Prop where
  lower : 1488 ≤ s.regs.rsp.toNat
  upper : s.regs.rsp.toNat + 8 ≤ 2^64
  aligned : s.regs.rsp.toNat % 16 = 8

theorem disjoint_slice {r : Region} {a b x y : Nat}
    (valid : r.Valid) (afit : a + x ≤ r.bytes) (bfit : b + y ≤ r.bytes)
    (apart : a + x ≤ b) :
    (regionSlice r a x).Disjoint (regionSlice r b y) := by
  intro p pair
  have lower : r.base.toNat + r.bytes ≤ 2^64 := valid
  have anow : (regionSlice r a x).base.toNat = r.base.toNat + a := by
    change (r.base + BitVec.ofNat 64 a).toNat = _
    by_cases ax : x = 0
    · have impossible : (regionSlice r a x).Contains p := pair.1
      simp only [Region.Contains, regionSlice, ax, Nat.add_zero] at impossible
      omega
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : a < 2^64), Nat.mod_eq_of_lt (by omega)]
  have bnow : (regionSlice r b y).base.toNat = r.base.toNat + b := by
    change (r.base + BitVec.ofNat 64 b).toNat = _
    by_cases bx : y = 0
    · have impossible : (regionSlice r b y).Contains p := pair.2
      simp only [Region.Contains, regionSlice, bx, Nat.add_zero] at impossible
      omega
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : b < 2^64), Nat.mod_eq_of_lt (by omega)]
  have ainside := pair.1
  have binside := pair.2
  change (regionSlice r a x).base.toNat ≤ p.toNat ∧ p.toNat < (regionSlice r a x).base.toNat + x at ainside
  change (regionSlice r b y).base.toNat ≤ p.toNat ∧ p.toNat < (regionSlice r b y).base.toNat + y at binside
  rw [anow] at ainside
  rw [bnow] at binside
  omega

theorem scratch_disjoint (s : Cpu) (valid : (scratchRegion s).Valid) :
    (packetBuffer s).Disjoint (inputBuffer s) ∧
    (packetBuffer s).Disjoint (maskBuffer s) ∧
    (inputBuffer s).Disjoint (maskBuffer s) := by
  exact ⟨disjoint_slice valid (by simp [scratchRegion]) (by simp [scratchRegion]) (by decide),
    disjoint_slice valid (by simp [scratchRegion]) (by simp [scratchRegion]) (by decide),
    disjoint_slice valid (by simp [scratchRegion]) (by simp [scratchRegion]) (by decide +revert)⟩

theorem private_stack_valid {s : Cpu} (loan : StackLoan s) : (privateStack s).Valid := by
  change (s.regs.rsp - 1488#64).toNat + 1488 ≤ 2^64
  have low := loan.lower
  have high := s.regs.rsp.isLt
  rw [BitVec.toNat_sub]
  change (2^64 - 1488 + s.regs.rsp.toNat) % 2^64 + 1488 ≤ 2^64
  have subtract : 2^64 - 1488 + s.regs.rsp.toNat = (s.regs.rsp.toNat - 1488) + 2^64 := by omega
  rw [subtract, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem stack_child_aligned {s : Cpu} (loan : StackLoan s) :
    (s.regs.rsp - 64#64).toNat % 16 = 8 := by
  have low := loan.lower
  have high := s.regs.rsp.isLt
  have parity := loan.aligned
  rw [BitVec.toNat_sub]
  change (2^64 - 64 + s.regs.rsp.toNat) % 2^64 % 16 = 8
  have subtract : 2^64 - 64 + s.regs.rsp.toNat = (s.regs.rsp.toNat - 64) + 2^64 := by omega
  have fit : s.regs.rsp.toNat - 64 < 2^64 := lt_of_le_of_lt (Nat.sub_le _ _) high
  rw [subtract, Nat.add_mod_right, Nat.mod_eq_of_lt fit]
  omega

def copySource (s : Cpu) : Callee → Region
  | .copyHeader => regionSlice (challengeRegion s) 88 47
  | .copyIV => regionSlice (challengeRegion s) 72 16
  | .copyMasked => regionSlice (scratchRegion s) 11120 47
  | .ctr | .sendPacket => ⟨0, 0⟩

def copyTarget (s : Cpu) : Callee → Region
  | .copyHeader => regionSlice (scratchRegion s) 11040 47
  | .copyIV => regionSlice (scratchRegion s) 6800 16
  | .copyMasked => regionSlice (scratchRegion s) 6816 47
  | .ctr | .sendPacket => ⟨0, 0⟩

def CopyBranch (branch : Callee) : Prop :=
  branch = .copyHeader ∨ branch = .copyIV ∨ branch = .copyMasked

theorem copy_geometries (original : Cpu) {branch : Callee} (copy : CopyBranch branch)
    (scratch : (scratchRegion original).Valid) (source : (challengeRegion original).Valid)
    (disjoint : (challengeRegion original).Disjoint (scratchRegion original)) :
    (copySource original branch).Valid ∧ (copyTarget original branch).Valid ∧
    (copySource original branch).Disjoint (copyTarget original branch) ∧
    (∀ p, (copySource original branch).Contains p →
      (challengeRegion original).Contains p ∨ (scratchRegion original).Contains p) ∧
    ∀ p, (copyTarget original branch).Contains p → (scratchRegion original).Contains p := by
  have scratchValid (off width : Nat) (fits : off + width ≤ 65536) :=
    regionSlice_valid (scratchRegion original) off width scratch fits
  have challengeValid (off width : Nat) (fits : off + width ≤ 136) :=
    regionSlice_valid (challengeRegion original) off width source fits
  have inScratch (off width : Nat) (fits : off + width ≤ 65536) :=
    regionSlice_inside (scratchRegion original) off width scratch fits
  have inChallenge (off width : Nat) (fits : off + width ≤ 136) :=
    regionSlice_inside (challengeRegion original) off width source fits
  rcases copy with rfl | rfl | rfl
  · refine ⟨challengeValid 88 47 (by decide), scratchValid 11040 47 (by decide),
      ?_, fun p h => .inl (inChallenge 88 47 (by decide) p h), inScratch 11040 47 (by decide)⟩
    intro p pair
    exact disjoint p ⟨inChallenge 88 47 (by decide) p pair.1, inScratch 11040 47 (by decide) p pair.2⟩
  · refine ⟨challengeValid 72 16 (by decide), scratchValid 6800 16 (by decide),
      ?_, fun p h => .inl (inChallenge 72 16 (by decide) p h), inScratch 6800 16 (by decide)⟩
    intro p pair
    exact disjoint p ⟨inChallenge 72 16 (by decide) p pair.1, inScratch 6800 16 (by decide) p pair.2⟩
  · refine ⟨scratchValid 11120 47 (by decide), scratchValid 6816 47 (by decide),
      ?_, fun p h => .inr (inScratch 11120 47 (by decide) p h), inScratch 6816 47 (by decide)⟩
    intro p pair
    exact disjoint_slice (a := 6816) (b := 11120) (x := 47) (y := 47) scratch
      (by change 6816 + 47 ≤ 65536; decide) (by change 11120 + 47 ≤ 65536; decide)
      (by decide) p ⟨pair.2, pair.1⟩

def discv5Region (r : Region) : Discv5.Baseline.Region := ⟨r.base, r.bytes⟩

theorem call_stack_slice {initial child : Cpu} (loan : StackLoan initial)
    (childSP : child.regs.rsp = initial.regs.rsp - 64#64) :
    (Discv5.Copy.X86_64.stack child).Valid ∧
      ∀ p, (Discv5.Copy.X86_64.stack child).Contains p → (privateStack initial).Contains p := by
  have eq : Discv5.Copy.X86_64.stack child = discv5Region (regionSlice (privateStack initial) 1424 8) := by
    unfold Discv5.Copy.X86_64.stack discv5Region regionSlice privateStack
    simp only [childSP]
    apply congrArg (fun address => Discv5.Baseline.Region.mk address 8)
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [eq]
  exact ⟨regionSlice_valid _ _ _ (private_stack_valid loan) (by change 1424 + 8 ≤ 1488; decide),
    regionSlice_inside _ _ _ (private_stack_valid loan) (by change 1424 + 8 ≤ 1488; decide)⟩

theorem copy_entry {initial child : Cpu} {branch : Callee} (branchKind : CopyBranch branch)
    (grants : Discv5.Copy.X86_64.Grants)
    (stack : StackLoan initial)
    (scratch : (scratchRegion initial).Valid)
    (challenge : (challengeRegion initial).Valid)
    (inputApart : (challengeRegion initial).Disjoint (scratchRegion initial))
    (stackApart : (privateStack initial).Disjoint (scratchRegion initial))
    (codeApart : (Discv5.Copy.X86_64.code child).Disjoint (discv5Region (scratchRegion initial)))
    (src : Discv5.Copy.X86_64.source child = discv5Region (copySource initial branch))
    (dst : Discv5.Copy.X86_64.destination child = discv5Region (copyTarget initial branch))
    (sp : child.regs.rsp = initial.regs.rsp - 64#64)
    (loaded : Discv5.Copy.X86_64.ImageLoaded child.rip child.mem)
    (live : child.ms = none) (forward : child.flags.df = false)
    (codeValid : (Discv5.Copy.X86_64.code child).Valid)
    (returnCanonical : canonical (Discv5.Copy.X86_64.continuation child) = true)
    (returnOutside : ¬(Discv5.Copy.X86_64.code child).Contains (Discv5.Copy.X86_64.continuation child))
    (returnExecutable : grants.executable (Discv5.Copy.X86_64.continuation child))
    (execute : ∀ p, (Discv5.Copy.X86_64.code child).Contains p → grants.executable p)
    (readSlot : ∀ p, (challengeRegion initial).Contains p → grants.readable p)
    (readScratch : ∀ p, (scratchRegion initial).Contains p → grants.readable p)
    (readStack : ∀ p, (privateStack initial).Contains p → grants.readable p)
    (writeScratch : ∀ p, (scratchRegion initial).Contains p → grants.writable p) :
    Discv5.Copy.X86_64.Entry grants child := by
  obtain ⟨inputValid, outputValid, separate, inputCovered, outputCovered⟩ :=
    copy_geometries initial branchKind scratch challenge inputApart
  have ⟨stackValid, stackCovered⟩ := call_stack_slice stack sp
  have sourceValid : (Discv5.Copy.X86_64.source child).Valid := by rw [src]; exact inputValid
  have targetValid : (Discv5.Copy.X86_64.destination child).Valid := by rw [dst]; exact outputValid
  have inputIn (p : Val) (h : (Discv5.Copy.X86_64.source child).Contains p) :
      (copySource initial branch).Contains p := by
    rw [src] at h
    exact h
  have outputIn (p : Val) (h : (Discv5.Copy.X86_64.destination child).Contains p) :
      (copyTarget initial branch).Contains p := by
    rw [dst] at h
    exact h
  refine ⟨loaded, live, forward, codeValid, sourceValid, targetValid, stackValid,
    ?_, ?_, ?_, sp.symm ▸ stack_child_aligned stack, returnCanonical,
    returnOutside, returnExecutable, execute, ?_, fun p hp => readStack p (stackCovered p hp), ?_⟩
  · intro p a b
    exact separate p ⟨inputIn p a, outputIn p b⟩
  · intro p a b
    exact codeApart p a (outputCovered p (outputIn p b))
  · intro p a b
    exact stackApart p ⟨stackCovered p a, outputCovered p (outputIn p b)⟩
  · intro p here
    rcases inputCovered p (inputIn p here) with h | h
    · exact readSlot p h
    · exact readScratch p h
  · intro p here
    exact writeScratch p (outputCovered p (outputIn p here))

end Discv5.SendWhoareyou.X86_64

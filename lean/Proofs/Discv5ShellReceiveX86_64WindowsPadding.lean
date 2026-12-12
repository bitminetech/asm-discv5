import Proofs.Discv5ShellReceiveX86_64WindowsPacket
import Proofs.Discv5ShellReceiveX86_64LinuxPadding

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline

set_option maxRecDepth 4096
open Discv5.ShellReceive.X86_64.Linux
  (paddingInstruction advancePadding padding_zero padding_nonzero PaddingExit zeroBytes)

private def paddingSlot : Fin chunks.length := ⟨59, by decide⟩

theorem paddingDecode : decode (Site.wrapper paddingSlot).encoding = some paddingInstruction := by
  decide +kernel

def PaddingLoan (g : Discv5.ShellNow.X86_64.Windows.Grants) (owner s : Cpu) (n : Nat) : Prop :=
  ∀ j < n, Writes g owner (s.regs.rdi + BitVec.ofNat 64 j) 1

private theorem padding_byte_frame {owner s : Cpu} (stable : Frame owner s)
    (allowed : InLoan (ownerWrites owner) s.regs.rdi 1) : Frame owner (advancePadding s) := by
  intro a outside
  have away : a ≠ s.regs.rdi := by
    intro same
    obtain ⟨region, covers, inside⟩ := allowed 0 (by decide)
    apply outside region covers
    simpa [same] using inside
  change (s.mem.write s.regs.rdi 0).read a = _
  rw [Mem.read_write_ne _ _ _ _ away]
  exact stable a outside

private theorem retire_padding {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (live : s.ms = none)
    (pc : s.rip = owner.rip + 0xfb) (stable : Frame owner s)
    (allowed : s.regs.rcx ≠ 0 → Writes g owner s.regs.rdi 1) :
    Replay g api owner socket s none [.nativeInstruction (observe s paddingInstruction)] []
      (step paddingInstruction s) none := by
  have region : (⟨owner.rip, body.length⟩ : Region) ∈ linkedCode owner := by
    simp [linkedCode, codeRegions]
  have loaded := stable_loaded entry stable region entry.wrapper
  apply retire_wrapper entry loaded paddingSlot live pc paddingDecode
  constructor
  · simp [observe, Discv5.ShellReceive.X86_64.Linux.observe, paddingInstruction]
  · intro p n seen
    change (if s.regs.rcx = 0 then none else some (s.regs.rdi, 1)) = some (p, n) at seen
    by_cases exhausted : s.regs.rcx = 0#64
    · simp [exhausted] at seen
    · simp [exhausted] at seen
      obtain ⟨rfl, rfl⟩ := seen
      exact allowed exhausted

/-- Each nonzero REP iteration writes one byte and remains at the REP
instruction. The zero iteration leaves without a memory access. -/
theorem pad_run {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (n : Nat) (bounded : n ≤ 7)
    (live : s.ms = none) (pc : s.rip = owner.rip + 0xfb) (stable : Frame owner s)
    (allowed : PaddingLoan g owner s n) (count : s.regs.rcx = BitVec.ofNat 64 n)
    (forward : s.flags.df = false) (byte : s.regs.rax = 0) :
    ∃ out trace, Replay g api owner socket s none trace [] out none ∧
      trace.length = n + 1 ∧ PaddingExit s out n ∧ Frame owner out := by
  induction n generalizing s with
  | zero =>
    have run := retire_padding entry live pc stable (fun nonzero => False.elim (nonzero count))
    rw [padding_zero live count] at run
    exact ⟨_, _, run, rfl,
      ⟨rfl, rfl, by simp [Cpu.setRip], count, fun _ _ _ => rfl, rfl, rfl, forward⟩, stable⟩
  | succ n ih =>
    have nonzero : s.regs.rcx ≠ 0 := by
      rw [count]
      intro z
      have num := congrArg BitVec.toNat z
      change (n + 1) % 2^64 = 0 at num
      rw [Nat.mod_eq_of_lt (by omega)] at num
      omega
    have current : Writes g owner s.regs.rdi 1 := by
      simpa using allowed 0 (by omega)
    let next := advancePadding s
    have more : PaddingLoan g owner next n := by
      intro j jfit
      change Writes g owner (s.regs.rdi + 1#64 + BitVec.ofNat 64 j) 1
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact allowed (1 + j) (by omega)
    have nextCount : next.regs.rcx = BitVec.ofNat 64 n := by
      change s.regs.rcx - 1 = _
      rw [count, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨out, trace, tail, size, exit, finalFrame⟩ :=
      ih (s := next) (by omega) live pc (padding_byte_frame stable current.1)
        more nextCount forward byte
    have head := retire_padding entry live pc stable (fun _ => current)
    rw [padding_nonzero live forward byte nonzero] at head
    refine ⟨out, .nativeInstruction (observe s paddingInstruction) :: trace, head.append tail,
      by simp only [List.length_cons, size], ?_, finalFrame⟩
    obtain ⟨mem, returned, ptr, done, same, stopped, flags, df⟩ := exit
    refine ⟨mem, returned, ?_, done, ?_, stopped, flags, df⟩
    · rw [ptr]
      change s.regs.rdi + 1#64 + BitVec.ofNat 64 n = _
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      congr 2
      omega
    · intro r notPointer notCount
      rw [same r notPointer notCount]
      cases r <;> simp_all [next, advancePadding, Regs.get]

private def packetToStatus : Instr := ⟨.jmp (.rel 54), 2⟩
private def jumpSlot : Fin chunks.length := ⟨60, by decide⟩

private theorem jumpDecode : decode (Site.wrapper jumpSlot).encoding = some packetToStatus := by
  decide +kernel

/-- The accepted-sender path publishes the header, writes at most seven
zero bytes after the datagram, and reaches the common status instruction. -/
theorem publish_packet {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (live : s.ms = none)
    (pc : s.rip = owner.rip + 0xd3) (stable : Frame owner s)
    (output : s.regs.r12 = owner.regs.rdx) (forward : s.flags.df = false)
    (size : s.regs.r14.toNat ≤ packetCapacity) :
    ∃ out trace, Replay g api owner socket s none trace [] out none ∧
      trace.length ≤ 18 ∧ out.rip = owner.rip + 0x135 ∧ out.ms = none ∧
      out.regs.rsp = s.regs.rsp ∧ Frame owner out ∧
      out.mem = zeroBytes (packetMemory s.mem owner.regs.rdx s.regs.r14)
        (owner.regs.rdx + (s.regs.r14 + 56)) (tailPadding s.regs.r14.toNat) := by
  let p := packetState s 9
  let n := tailPadding s.regs.r14.toNat
  obtain ⟨pPC, pLive, pMem, pRegs, pDF⟩ := packet_layout s live 9 (by decide)
  change p.rip = _ at pPC
  change p.mem = _ at pMem
  change p.regs = _ at pRegs
  have first := packet_setup entry stable live output pc 9 (by decide)
  have pFrame := packet_frame entry stable live output 9 (by decide)
  have pSite : p.rip = owner.rip + 0xfb := by
    rw [pPC, pc, BitVec.add_assoc]
    rfl
  have pCount : p.regs.rcx = BitVec.ofNat 64 n := by
    rw [pRegs]
    exact Discv5.ShellReceive.WindowsWait.paddingWord _ size
  have pPtr : p.regs.rdi = owner.regs.rdx + (s.regs.r14 + 56) := by
    rw [pRegs]
    simp [output]
  have pZero : p.regs.rax = 0 := by rw [pRegs]; rfl
  have bound : n ≤ 7 := Nat.le_of_lt_succ (tailPadding_lt _)
  have pLoan : PaddingLoan g owner p n := by
    intro j jfit
    have endFit := Discv5.ShellReceive.WindowsWait.roundedPacket_fits _ size
    rw [Discv5.ShellReceive.WindowsWait.roundedPacket_toNat _ size] at endFit
    have inside : (event owner).Contains (p.regs.rdi + BitVec.ofNat 64 j) := by
      rw [pPtr]
      have whereByte : owner.regs.rdx + (s.regs.r14 + 56) + BitVec.ofNat 64 j =
          (event owner).base + BitVec.ofNat 64 (s.regs.r14.toNat + 56 + j) := by
        change owner.regs.rdx + (s.regs.r14 + 56#64) + BitVec.ofNat 64 j = _
        rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.add_assoc]
        rfl
      rw [whereByte]
      change j < tailPadding s.regs.r14.toNat at jfit
      simpa using event_contains entry (s.regs.r14.toNat + 56 + j) 1 (by omega) (i := 0) (by decide)
    have writable : event owner ∈ ownerWrites owner := by simp [ownerWrites]
    have point (k : Nat) (small : k < 1) : (event owner).Contains
        (p.regs.rdi + BitVec.ofNat 64 j + BitVec.ofNat 64 k) := by
      have zero : k = 0 := by omega
      subst k
      simpa using inside
    exact ⟨fun k small => ⟨event owner, writable, point k small⟩,
      fun k small => entry.writes _ writable _ (point k small)⟩
  obtain ⟨v, padTrace, padding, padLen, exit, vFrame⟩ :=
    pad_run entry n bound pLive pSite pFrame pLoan pCount (pDF.trans forward) pZero
  have vLive : v.ms = none := exit.live.trans pLive
  have vSite : v.rip = owner.rip + 0xfd := by
    rw [exit.pc, pSite, BitVec.add_assoc]
    rfl
  have target : canonical (v.rip + 2 + 54) = true := by
    let region : Region := ⟨owner.rip, body.length⟩
    have linked : region ∈ linkedCode owner := by simp [region, linkedCode, codeRegions]
    have valid := entry.regionsValid region (by simp [linked])
    have addr : region.Contains (owner.rip + 0x135) :=
      Discv5.Bucket.X86_64.offset_in valid (by decide : 0x135 < body.length)
    simpa [vSite, BitVec.add_assoc] using (entry.execute _ linked _ addr).2
  let out := step packetToStatus v
  have ended : out = {v with rip := owner.rip + 0x135} := by
    dsimp [out]
    rw [packetToStatus, step_jmp_rel 54 vLive target]
    simp [vSite, BitVec.add_assoc]
  have region : (⟨owner.rip, body.length⟩ : Region) ∈ linkedCode owner := by
    simp [linkedCode, codeRegions]
  have loaded := stable_loaded entry vFrame region entry.wrapper
  have last := retire_wrapper (error := none) entry loaded jumpSlot vLive vSite jumpDecode (by
    simp [AccessLoan, observe, Discv5.ShellReceive.X86_64.Linux.observe, packetToStatus])
  refine ⟨out, _, (first.append padding).append last, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [packetTrace, padLen]
    omega
  · rw [ended]
  · rw [ended]
    exact vLive
  · rw [ended]
    change v.regs.get .rsp = s.regs.rsp
    rw [exit.otherRegs .rsp (by decide) (by decide)]
    change p.regs.rsp = s.regs.rsp
    rw [pRegs]
  · simpa [Frame, ended] using vFrame
  · rw [ended]
    change v.mem = _
    rw [exit.memory, pMem, pPtr, output]
    rfl

end Discv5.ShellReceive.X86_64.Windows

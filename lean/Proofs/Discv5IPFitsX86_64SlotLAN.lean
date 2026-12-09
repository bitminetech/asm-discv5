import Proofs.Discv5IPFitsX86_64Prefix

namespace Discv5.IPFits.X86_64

open X86
open Discv5.IPLAN.X86_64 (sub_zf_q)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem test_lan_policy {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 45 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if (policy initial).limitLAN then 52 else 48) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧ trace.length = 3 := by
  have address : ({base := some .rsp, disp := 24} : Ea).addr s (s.rip + 5#64) = scratchWord initial 24 := by
    change s.regs.rsp + 0#64 + 24#64 = _
    rw [BitVec.add_zero, cursor.sp]
    rfl
  obtain ⟨load, c46⟩ := cursor.loadWord (j := 46) entry .rax {base := some .rsp, disp := 24}
    (scratchWord initial 24) 5 (by decide) rfl address rfl rfl
  let a := moveValue s .rax (s.mem.readSize .q (scratchWord initial 24)) (sitePC initial.rip 46)
  have state : a.regs.rax = stateBase initial := args.args.state
  let policyAddress := stateBase initial + 0x828#64
  have located : ({base := some .rax, disp := 0x828} : Ea).addr a (a.rip + 8#64) = policyAddress := by
    change a.regs.rax + 0#64 + 0x828#64 = _
    rw [BitVec.add_zero, state]
  let compared := (a.setFlags (Flags.sub .q (a.mem.readSize .q policyAddress) 0 a.flags)).setRip (sitePC initial.rip 47)
  have effect : step (instructionAt 46) a = compared := by
    rw [show instructionAt 46 = ⟨.bin .cmp .q (.mem {base := some .rax, disp := 0x828}) (.imm 0), 8⟩ from rfl,
      step_cmp_mem_imm .q _ 0 c46.live rfl, located, c46.here, next_pc _ 46 47 8 (by decide)]
    rfl
  have compare := c46.retireAt entry effect
  have c47 : Cursor initial 47 compared := c46.keep rfl rfl rfl rfl
  have word := policy_word entry c46.memory (off := 32) (by decide)
  have addr : stateBase initial + 0x808#64 + BitVec.ofNat 64 32 = policyAddress := by
    rw [BitVec.add_assoc]
    rfl
  rw [addr] at word
  have tested : Cc.ne.eval compared.flags = (policy initial).limitLAN := by
    change (!(Flags.sub .q (a.mem.readSize .q policyAddress) 0 a.flags).zf) = _
    rw [sub_zf_q, word]
    rfl
  obtain ⟨jump, next⟩ := c47.branchAt (yes := 52) (no := 48) entry .ne 2 14
    (policy initial).limitLAN tested rfl rfl rfl
  exact ⟨_, _, load.append (compare.append jump), next,
    args.preserve rfl rfl rfl rfl rfl rfl, rfl, by simp⟩

theorem slot_lan_entry {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 49 s) {i : Nat} (listed : i < slots)
    (argument : s.regs.rdi = slotBase initial i + 0x48#64)
    (family : IPLAN.X86_64.inputFamily (entered initial s .slotLAN) = 4 ∨
      IPLAN.X86_64.inputFamily (entered initial s .slotLAN) = 6) :
    IPLAN.X86_64.Entry g.toGrants (entered initial s .slotLAN) := by
  have table := table_valid entry
  change (tableBase initial).toNat + slots * stride ≤ 2^64 at table
  have offset : i * stride + 72 + 32 ≤ slots * stride := by
    simp only [slots, stride] at *
    omega
  have start := slot_point_nat entry (off := 72) listed (by decide)
  have valid : (Discv5.Baseline.Region.mk s.regs.rdi 32).Valid := by
    change s.regs.rdi.toNat + 32 ≤ 2^64
    rw [argument, start]
    omega
  apply LANCall.entry (site := .slotLAN) entry cursor rfl valid family
  intro a found
  right
  change (s.regs.rdi + 8#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rdi + 8#64).toNat + 24 at found
  rw [argument, BitVec.add_assoc] at found
  change (slotBase initial i + BitVec.ofNat 64 80).toNat ≤ a.toNat ∧
    a.toNat < (slotBase initial i + BitVec.ofNat 64 80).toNat + 24 at found
  have inputStart := slot_point_nat entry (off := 80) listed (by decide)
  rw [inputStart] at found
  change (tableBase initial).toNat ≤ a.toNat ∧ a.toNat < (tableBase initial).toNat + slots * stride
  omega

theorem slot_endpoint {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (stable : stableBytes initial s) {i : Nat} (listed : i < slots) :
    endpoint s.mem (slotBase initial i + 0x48#64) = (slot initial i).endpoint := by
  have family := slot_word entry stable (i := i) (off := 80) listed (by decide)
  have low := slot_word entry stable (i := i) (off := 88) listed (by decide)
  have high := slot_word entry stable (i := i) (off := 96) listed (by decide)
  simp only [slot, endpoint, IPLAN.X86_64.endpointAddress, BitVec.add_assoc]
  change s.mem.readSize .q (slotBase initial i + 80#64) = _ at family
  change s.mem.readSize .q (slotBase initial i + 88#64) = _ at low
  change s.mem.readSize .q (slotBase initial i + 96#64) = _ at high
  change (⟨s.mem.readSize .q (slotBase initial i + 80#64),
      ⟨s.mem.readSize .q (slotBase initial i + 88#64), s.mem.readSize .q (slotBase initial i + 96#64)⟩⟩ : Endpoint) =
    ⟨initial.mem.readSize .q (slotBase initial i + 80#64),
      ⟨initial.mem.readSize .q (slotBase initial i + 88#64), initial.mem.readSize .q (slotBase initial i + 96#64)⟩⟩
  rw [family, low, high]

end Discv5.IPFits.X86_64

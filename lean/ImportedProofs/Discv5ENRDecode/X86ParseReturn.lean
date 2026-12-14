import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86ParseFrame
import ImportedProofs.Discv5ENRDecode.PortablePrefix

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Status Record)

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu} {extent off : Nat}
  {wire : ByteArray} {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Rlp.Baseline.Event}

open Portable (malformedRecordReference)

def afterParse (u : Cpu) : Cpu :=
  {afterTest u with rip := if u.regs.get .rax = 0 then u.rip + 9#64 else u.rip + 1049#64}

theorem parse_status (u : Cpu) (live : u.ms = none) (target : canonical (u.rip + 1049#64) = true) :
    execute Block.at109.ops u = afterParse u := by
  have test := test_effect u live
  unfold testStatus at test
  simp only [Block.ops, execute, List.foldl_cons, List.foldl_nil]
  rw [test, step_jcc _ _ (by exact live) (by
    intro _
    change canonical (u.rip + 3#64 + 6#64 + 1040#64) = true
    simp only [BitVec.add_assoc]; exact target)]
  simp [afterParse, afterTest, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero,
    Value.trunc_q, BitVec.add_assoc]

theorem Parsed.status_replay (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) (h : ParseMapping base layout a s extent off wire)
    (sep : ParseSeparation base layout s) :
    LinkedReplay (family base layout) a u (parentTrace Block.at109.ops u) (afterParse u) ∧
      Frame s (afterParse u) := by
  have f := p.frame run h sep
  have target : canonical (u.rip + 1049#64) = true := by
    rw [p.pc, BitVec.add_assoc]
    exact (h.code.code 1158 (by rw [size_eq]; decide)).1
  have effect := parse_status u f.live target
  have data : DataGrants a Block.at109.ops u := ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have steps := Block.replay .at109 p.pc (p.image run h sep) h.code data (by rw [effect]; exact f.live)
  rw [effect] at steps
  exact ⟨steps, f.live, f.stack, f.link, f.saved⟩

theorem Parsed.error_status (p : Parsed base layout a s t u extent off wire len trace)
    {failure : Status} (bad : Discv5.RLPDecode.reference .enr wire = .error failure) :
    u.regs.get .rax ≠ 0 := by
  have result := p.result
  unfold Discv5.RLPDecode.Invocation.resultAt at result
  simp only [parseInvocation, bad] at result
  exact fun eq => result.2.1 (by rw [eq]; rfl)

theorem Parsed.success (p : Parsed base layout a s t u extent off wire len trace)
    {rows : Array Record} (ok : Discv5.RLPDecode.reference .enr wire = .ok rows) :
    (afterParse u).rip = base + 118#64 ∧ Rlp.Layout.ItemsAt u.mem.read (tableRegion s) 24 rows ∧
      Rlp.Reference.WellFormed rows wire := by
  have result := p.result
  unfold Discv5.RLPDecode.Invocation.resultAt at result
  simp only [parseInvocation, ok] at result
  have zero : u.regs.get .rax = 0 := BitVec.toNat_inj.mp result.1
  refine ⟨?_, result.2.1, result.2.2.1⟩
  simp only [afterParse, if_pos zero, p.pc, BitVec.add_assoc]
  rfl

theorem Parsed.reject (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) (h : ParseMapping base layout a s extent off wire)
    (sep : ParseSeparation base layout s) {size : Nat} (enough : 10240 ≤ size)
    {failure : Status} (bad : Discv5.RLPDecode.reference .enr wire = .error failure) :
    reference size wire = .invalidRecord ∧
    ∃ seen out, Limited 32 (family base layout) a u seen out ∧
      seen = blockEvents base .at109 {} ++ rejectEvents base s ∧
      Returned s (badRecord (afterParse u)) out ∧ out.regs.get .rax = 4 ∧ out.mem = u.mem := by
  obtain ⟨steps, f⟩ := p.status_replay run h sep
  have pc : (afterParse u).rip = base + 1158#64 := by
    simp only [afterParse, if_neg (p.error_status bad), p.pc, BitVec.add_assoc]; rfl
  have image := steps.keeps_code ⟨h.code.code, h.code.separate⟩ (p.image run h sep)
  obtain ⟨_, out, ⟨tail, tailBound⟩, tailEq, returned, status, mem⟩ := h.toEntryRights.reject pc f image
  have firstEq : parentTrace Block.at109.ops u = blockEvents base .at109 {} :=
    trace109 (p.after run).live rfl p.pc
  exact ⟨malformedRecordReference enough len bad, _, out, ⟨steps.append tail, by count_steps⟩,
    by rw [firstEq, tailEq], returned, status, mem⟩

end Discv5.ENRDecode.X86_64

import ImportedProofs.Discv5ReseedRISCV64.CopySchedule
import Equal.Discv5LoadBERISCV64
import Proofs.Discv5LoadBERISCV64Replay

namespace Discv5.PacketDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (LinuxMapping)
open Discv5.LoadBE.RISCV64 (Site Encoding Completed EnvironmentSame)


set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

private theorem same_native_retirement (m out : Machine) (width : Nat) (op : instruction)
    (meaning : executeSupported op = Discv5.LoadBE.RISCV64.executeLeaf op)
    (retired : (Discv5.LoadBE.RISCV64.retireDecoded width op).run m = .ok true out) :
    (retireScalar width op).run m = .ok true out := by
  simp only [retireScalar, Discv5.LoadBE.RISCV64.retireDecoded, meaning, SailPort.run_bind] at retired ⊢
  cases read : (get_arch_pc ()).run m with
  | error err state =>
    rw [read] at retired
    cases retired
  | ok pc state =>
    simp only [read] at retired ⊢
    cases next : (set_next_pc (pc + BitVec.ofNat 64 width)).run state with
    | error err failed =>
      rw [next] at retired
      cases retired
    | ok _ before =>
      simp only [next] at retired ⊢
      cases response : (Discv5.LoadBE.RISCV64.executeLeaf op).run before with
      | error err failed =>
        rw [response] at retired
        cases retired
      | ok result after =>
        simp only [response] at retired ⊢
        cases result <;> simp only [SailPort.run_pure, SailPort.run_bind] at retired ⊢
        all_goals first | exact retired | cases retired

theorem retire_load_be_site {m out : Machine} {site : Site}
    (member : site ∈ Discv5.LoadBE.RISCV64.sites)
    (retired : (Discv5.LoadBE.RISCV64.retireDecoded site.encoding.width site.instr).run m = .ok true out) :
    (retireScalar site.encoding.width site.instr).run m = .ok true out := by
  simp only [Discv5.LoadBE.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact retired | exact same_native_retirement _ _ _ _ rfl retired

theorem replay_load_be_step {m out : Machine} {site : Site}
    (member : site ∈ Discv5.LoadBE.RISCV64.sites)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (fetched : (fetch ()).run m = .ok site.encoding.fetchResult m)
    (decoded : site.encoding.decode.run m = .ok site.instr m)
    (retired : (Discv5.LoadBE.RISCV64.retireDecoded site.encoding.width site.instr).run m = .ok true out) :
    stepScalar.run m = .ok (some site.instr) out := by
  have parsed : decodeFetched m site.encoding.fetchResult = some (site.encoding.width, .ok site.instr m) := by
    cases shape : site.encoding <;>
      simpa [shape, Encoding.fetchResult, Encoding.width, Encoding.decode, decodeFetched] using decoded
  apply stepScalar_of_fetch fetched parsed compressed
  exact retire_load_be_site member retired

inductive LoadBENativePath (base : Addr) : Machine → List Discv5.LoadBE.RISCV64.Access → Machine → Prop
  | nil (s : Machine) : LoadBENativePath base s [] s
  | cons {before next final : Machine} {site : Site} {rest : List Discv5.LoadBE.RISCV64.Access}
      (member : site ∈ Discv5.LoadBE.RISCV64.sites)
      (retired : stepScalar.run before = .ok (some site.instr) next)
      (stable : EnvironmentSame before next)
      (tail : LoadBENativePath base next rest final) :
      LoadBENativePath base before
        (Discv5.LoadBE.RISCV64.observe (base + BitVec.ofNat 64 site.offset)
          site (Discv5.LoadBE.RISCV64.pointer before) :: rest) final

theorem load_be_native_path {base : Addr} {first before last : Machine} {mapping : LinuxMapping}
    {trace : List Discv5.LoadBE.RISCV64.Access} {code input : Discv5.Baseline.Region}
    (platform : Discv5.LoadBE.RISCV64.LinuxBoundary mapping first code input)
    (environment : EnvironmentSame first before)
    (run : Discv5.LoadBE.RISCV64.Retires base before trace last) :
    LoadBENativePath base before trace last := by
  induction run with
  | done s => exact .nil s
  | next site member pc fetched decoded retired stable rest ih =>
    exact .cons member (replay_load_be_step member (platform.profile _ environment).1 fetched decoded retired)
      stable (ih (environment.trans stable))

private theorem retires_code {base : Addr} {before final : Machine} {trace : List Discv5.LoadBE.RISCV64.Access}
    (valid : (Discv5.LoadBE.RISCV64.textRegion base).Valid)
    (retired : Discv5.LoadBE.RISCV64.Retires base before trace final) :
    ∀ event ∈ trace, (Discv5.LoadBE.RISCV64.textRegion base).Contains event.pc := by
  induction retired with
  | done => simp
  | next site member pc fetched decoded executed stable remaining ih =>
    intro event seen
    rcases List.mem_cons.mp seen with rfl | tail
    · have inside := (Discv5.LoadBE.RISCV64.site_geometry member).2.1
      exact (by
        have span := Discv5.LoadBE.RISCV64.address_span (off := site.offset) (n := 2) valid inside
        simpa [Discv5.LoadBE.RISCV64.observe] using span 0 (by decide))
    · exact ih event tail

theorem replay_registered_load_be {n : Nat} {mapping : LinuxMapping} {initial : Machine} {base : Addr}
    (entry : Discv5.LoadBE.RISCV64.Entry mapping initial base n) :
    ∃ (final : Machine) (trace : List Discv5.LoadBE.RISCV64.Access),
      LoadBENativePath base initial trace final ∧ trace.length = 7 * n + 4 ∧
      trace = Discv5.LoadBE.RISCV64.callTrace base (Discv5.LoadBE.RISCV64.pointer initial) n ∧
      (∀ event ∈ trace, Discv5.LoadBE.RISCV64.Granted mapping base initial n event) ∧
      final.regs.get? .PC = some (Discv5.LoadBE.RISCV64.link initial) ∧
      EnvironmentSame initial final ∧
      (Discv5.LoadBE.RISCV64.pointer final).toNat =
        Discv5.LoadBE.reference (Discv5.LoadBE.RISCV64.inputBytes mapping (Discv5.LoadBE.RISCV64.pointer initial) n) ∧
      Discv5.LoadBE.RISCV64.ScratchResult initial final
        (Discv5.LoadBE.RISCV64.inputBytes mapping (Discv5.LoadBE.RISCV64.pointer initial) n) := by
  have exactTheorem := _root_.RISCV64.discv5_load_be.equal
  obtain ⟨other, observed, _, length, _, unique⟩ := exactTheorem.termination mapping initial base n entry
  obtain ⟨final, run, returned, _, _, _⟩ := Discv5.LoadBE.RISCV64.replay_with_scratch entry
  let trace := Discv5.LoadBE.RISCV64.callTrace base (Discv5.LoadBE.RISCV64.pointer initial) n
  have done : Completed base initial final trace := ⟨run, returned,
    fun event member atLink => entry.linkOutside (atLink ▸ retires_code entry.codeExtent run event member)⟩
  have precise := unique final trace done
  have ticks : trace.length = 7 * n + 4 := precise.2 ▸ length
  have native := load_be_native_path entry.platform (EnvironmentSame.refl _) done.1
  obtain ⟨safe, _⟩ := exactTheorem.memorySafety mapping initial base n final trace entry done
  obtain ⟨returned, _, _, stable⟩ := exactTheorem.abi mapping initial base n final trace entry done
  obtain ⟨value, scratch⟩ := exactTheorem.reference mapping initial base n final trace entry done
  exact ⟨final, trace, native, ticks, rfl, safe, returned, stable, value, scratch⟩

end Discv5.PacketDecode.RISCV64

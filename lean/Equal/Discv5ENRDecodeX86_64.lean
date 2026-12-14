import Requirements.Discv5ENRDecodeX86_64

namespace Discv5.ENRDecode.X86_64

theorem baseline : Discv5.Baseline.Equal requirements := by
  constructor
  · intro layout d c env tick
    obtain ⟨obs, out, result⟩ := c.run env tick
    exact ⟨obs, out, result.ran, result.publication⟩
  · intro layout d c env tick
    obtain ⟨obs, out, result⟩ := c.run env tick
    exact ⟨obs, out, result.ran, result.stack, result.registers, result.platform, result.live⟩
  · intro layout d c env tick
    obtain ⟨obs, out, result⟩ := c.run env tick
    exact ⟨obs, out, result.ran, result.access, result.frame, rfl⟩
  · intro layout d c env tick
    obtain ⟨obs, out, result⟩ := c.run env tick
    exact ⟨obs, out, result.ran, result.bounded, result.live⟩
  · intro layout d c env tick
    obtain ⟨obs, out, result⟩ := c.run env tick
    exact ⟨obs, out, result.ran, result.races⟩
  · intro layout d a b
    exact a.public b
  · intro layout d c env tick
    obtain ⟨obs, out, result⟩ := c.run env tick
    exact ⟨obs, out, result.ran, result.publication⟩
  · intro layout d a b envA envB tickA tickB cost same
    obtain ⟨obs, u, v, first, second⟩ := a.public b envA envB tickA tickB same
    exact ⟨obs, obs, u, v, first, second, rfl⟩
  · intro layout d c env tick
    obtain ⟨obs, out, result⟩ := c.run env tick
    exact ⟨obs, out, result.ran, fun e h => (result.access e h).2.2⟩

end Discv5.ENRDecode.X86_64

theorem X86_64.discv5_enr_decode.equal :
    Discv5.Baseline.Equal Discv5.ENRDecode.X86_64.requirements :=
  Discv5.ENRDecode.X86_64.baseline

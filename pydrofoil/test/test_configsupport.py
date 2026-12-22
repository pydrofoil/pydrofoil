import pytest

from pydrofoil import configsupport
from pydrofoil.configsupport import ConfigError, merge, parse


BASE = """{
    "memory": {"size": 10, "regions": [1, 2]},
    "trace": {"None": null},
    "flag": true
}"""


def merged(override):
    return merge(parse(BASE), parse(override))._unpack_deep()


def test_merge():
    assert merged('{"memory": {"size": 20}}') == {
        "memory": {"size": 20, "regions": [1, 2]},
        "trace": {"None": None},
        "flag": True,
    }
    # arrays are replaced, not merged
    assert merged('{"memory": {"regions": [3]}}')["memory"]["regions"] == [3]
    assert merged('{}') == parse(BASE)._unpack_deep()


def test_merge_union_variant():
    res = merged('{"trace": {"Some": 5}}')
    assert res["trace"] == {"Some": 5}


def test_merge_errors():
    with pytest.raises(ConfigError) as info:
        merged('{"memory": {"sizee": 20}}')
    assert "memory.sizee" in str(info.value)
    with pytest.raises(ConfigError) as info:
        merged('{"flag": 1}')
    assert str(info.value) == (
        "can't override 'flag', which is a boolean, with an integer")
    with pytest.raises(ConfigError):
        merged('{"memory": 1}')


def test_parse_error():
    with pytest.raises(ConfigError) as info:
        parse('{"a": }')
    assert "line 1" in str(info.value)
